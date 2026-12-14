"""Differential fidelity checks of pastalean against CPython: in most cases `pastalean run` must print what CPython
prints, and two kinds check a refusal instead. Cases are found by layout, not listed:

- `example_scripts/fidelity/**/<name>.py` with `<name>.expected` beside it (PALC translates and compile-checks
  these programs too);
- `example_scripts/heap/**/<name>.py` with `<name>.expected` beside it: the same check, with `pastalean run --heap`.
  A program there without an expectation is not a case and draws no warning;
- `tests/fidelity_modules/<name>/` holding `main.py`, its sibling modules, and `expected.txt`;
- `tests/fidelity_reject/<name>.py` with `<name>.error` beside it: `pastalean translate --strict` must fail, and its
  standard error must contain the line in that file;
- `tests/fidelity_abort/<name>.py` with `<name>.error` beside it, for a program that CPython runs to completion but
  that the runtime has to refuse while it runs: CPython must finish it with status zero, and `pastalean run` must
  exit with a status above zero (not from a signal and not at the timeout) with the line in that file on its
  standard error. Standard output is not compared. Any other failure of the run also exits with a nonzero status,
  so that line has to be one that only the runtime's refusal prints.

A half-written or misplaced case fails the run, even when `--filter` would leave it out: a program without its
`.expected` or `.error` file (except under `example_scripts/heap`), such a file without its program, a case directory
without `main.py` or `expected.txt`, a `.py` or `.error` file in a subdirectory of `tests/fidelity_reject` or
`tests/fidelity_abort`, a file directly in `tests/fidelity_modules`, or, beside a heap program without an expectation,
a file named like it that is not a `.py`, `.lean` or `.expected` file. Names that start with `.` or `_` are passed
over. An `.error` file holds one non-blank line.

Where a case compares outputs, CPython's own output must equal the expectation too, so a wrong expectation cannot
hide. Under CPython, `import contracts` finds the repository's contract markers in a copy made in a temporary
directory, however the program spells the import.

Run with `uv run python tests/test_fidelity.py [--filter TEXT] [--jobs N] [--timeout SECONDS] [--pastalean CMD]
[--list]`.
"""

from __future__ import annotations

import argparse
import difflib
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SINGLE_DIR = ROOT / "example_scripts" / "fidelity"
HEAP_DIR = ROOT / "example_scripts" / "heap"
MODULES_DIR = ROOT / "tests" / "fidelity_modules"
REJECT_DIR = ROOT / "tests" / "fidelity_reject"
ABORT_DIR = ROOT / "tests" / "fidelity_abort"
CONTRACT_MARKERS = ROOT / "src" / "transpile" / "contract_passta.py"  # imports only typing

MAX_DIFF_LINES = 20
MAX_TAIL_LINES = 15
MAX_WIDTH = 200
CONTROL_CHARS = re.compile(r"[\x00-\x08\x0b-\x1f\x7f]")


@dataclass(frozen=True)
class Case:
    name: str       # repo-relative path without its suffix: what --filter matches and --list prints
    kind: str       # "single", "heap", "modules", "reject", or "abort"; "broken" for a half-written case
    program: Path   # the program to run, or to translate for a "reject" case; the path at fault when "broken"
    expected: Path  # CPython's stdout for it; for a "reject" or "abort" case, text its error output must contain
    note: str = ""  # when "broken": what is missing


@dataclass
class Run:
    code: int | None  # exit status; None when the command was killed at the timeout
    out: bytes
    err: bytes


@dataclass(frozen=True)
class Options:
    pastalean: list[str]  # the command that starts pastalean
    timeout: float        # limit for each command, in seconds
    shim_dir: Path        # holds contracts.py; it is the PYTHONPATH of every CPython run


def rel(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def find_pairs(directory: Path, kind: str, suffix: str, *, nested: bool, need_expected: bool) -> list[Case]:
    """The cases of `kind` in `directory`: each `<name>.py` that has `<name><suffix>` beside it. A program without
    one is a "broken" case when `need_expected` is set; otherwise it is left out, and a file beside it named like it
    that is not a `.py`, `.lean` or `<suffix>` file is a "broken" case. An expectation without its program is always a
    "broken" case, and so is a `.py` or `<suffix>` file in a subdirectory when `nested` is not set."""
    cases: list[Case] = []
    if not directory.is_dir():
        return cases
    find = directory.rglob if nested else directory.glob
    for program in sorted(p for p in find("*.py") if p.is_file()):
        expected = program.with_suffix(suffix)
        name = rel(program.with_suffix(""))
        if expected.is_file():
            cases.append(Case(name, kind, program, expected))
        elif need_expected:
            cases.append(Case(name, "broken", program, program, f"{program.name} has no {expected.name} beside it"))
        else:
            for near in sorted(p for p in program.parent.iterdir() if p.name.startswith(f"{program.stem}.")):
                if near.is_file() and near.suffix not in (".py", ".lean", suffix):
                    note = f"{near.name} is beside {program.name}, which has no {expected.name}"
                    cases.append(Case(rel(near), "broken", near, near, note))
    for expected in sorted(p for p in find(f"*{suffix}") if p.is_file()):
        if not expected.with_suffix(".py").is_file():
            note = f"{expected.name} has no {expected.stem}.py beside it"
            cases.append(Case(rel(expected.with_suffix("")), "broken", expected, expected, note))
    if not nested:
        for stray in sorted(p for p in directory.rglob("*") if p.is_file() and p.suffix in (".py", suffix)):
            folders = stray.relative_to(directory).parts[:-1]
            if folders and not any(part.startswith((".", "_")) for part in folders):
                note = f"{stray.name} is in a subdirectory; the cases of {rel(directory)} sit directly in it"
                cases.append(Case(rel(stray), "broken", stray, stray, note))
    return cases


def discover() -> list[Case]:
    """Every case under the five layouts, sorted by name. A half-written one comes back as a "broken" case."""
    cases = [
        *find_pairs(SINGLE_DIR, "single", ".expected", nested=True, need_expected=True),
        *find_pairs(HEAP_DIR, "heap", ".expected", nested=True, need_expected=False),
        *find_pairs(REJECT_DIR, "reject", ".error", nested=False, need_expected=True),
        *find_pairs(ABORT_DIR, "abort", ".error", nested=False, need_expected=True),
    ]
    if MODULES_DIR.is_dir():
        for directory in sorted(p for p in MODULES_DIR.iterdir() if p.is_dir() and not p.name.startswith((".", "_"))):
            program, expected = directory / "main.py", directory / "expected.txt"
            missing = [p.name for p in (program, expected) if not p.is_file()]
            if missing:
                note = f"{' and '.join(missing)} not found; a case directory needs main.py and expected.txt"
                cases.append(Case(rel(directory), "broken", directory, directory, note))
            else:
                cases.append(Case(rel(directory), "modules", program, expected))
        for stray in sorted(p for p in MODULES_DIR.iterdir() if p.is_file() and not p.name.startswith((".", "_"))):
            note = f"{stray.name} is not in a case directory (one holding main.py and expected.txt)"
            cases.append(Case(rel(stray), "broken", stray, stray, note))
    cases.sort(key=lambda c: c.name)
    return cases


# ---- running commands

_live: set[subprocess.Popen] = set()
_live_lock = threading.Lock()
_stopping = threading.Event()


def kill_group(proc: subprocess.Popen) -> None:
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass


def kill_live() -> None:
    with _live_lock:
        procs = list(_live)
    for proc in procs:
        if proc.returncode is None:
            kill_group(proc)


def run(cmd: list[str], cwd: Path, env: dict[str, str], timeout: float) -> Run:
    """Run `cmd` with stdin closed and its output captured. `uv run` and `lake` start grandchildren, so each
    command gets its own process group, and the whole group is killed when the command returns or times out: a
    descendant such as a Lean run cannot outlive its case."""
    if _stopping.is_set():
        return Run(130, b"", b"interrupted")
    try:
        proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, start_new_session=True)
    except OSError as e:
        return Run(127, b"", f"cannot start {cmd[0]}: {e}".encode())
    with _live_lock:
        _live.add(proc)
    if _stopping.is_set():  # the interrupt came after the check above and before kill_live() saw this process
        kill_group(proc)
    try:
        try:
            out, err = proc.communicate(timeout=timeout)
            return Run(proc.returncode, out, err)
        except subprocess.TimeoutExpired:
            kill_group(proc)
            try:
                out, err = proc.communicate(timeout=30)
            except subprocess.TimeoutExpired:  # a process that left the group still holds the pipes
                out, err = b"", b""
            return Run(None, out, err)
    finally:
        kill_group(proc)  # whatever the command left running in its group
        with _live_lock:
            _live.discard(proc)


def pastalean_env() -> dict[str, str]:
    env = dict(os.environ)
    env.setdefault("PASTALEAN_NO_DAEMON", "1")
    return env


def cpython_env(shim_dir: Path | None) -> dict[str, str]:
    """The environment for a CPython run, which uses `-s -B` and, unless the case has sibling modules, `-P`. `-s`
    leaves out the user site directory, `-B` writes no bytecode, and `-P` keeps the program's own directory off
    sys.path, so a single-file case cannot import its neighbors. `-I` is not used because it implies `-E`, which
    would ignore PYTHONHASHSEED. Without `-E`, every PYTHON* variable of the caller takes effect, so all of them are
    removed (a PYTHONPATH could shadow a case's own modules). What is left is the caller's environment plus a fixed
    hash seed and, when given, `shim_dir` as the whole PYTHONPATH."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env["PYTHONHASHSEED"] = "0"
    if shim_dir is not None:
        env["PYTHONPATH"] = str(shim_dir)
    return env


# ---- reports

def tidy(line: str) -> str:
    """One line for a report: control characters spelled out, a long line cut."""
    line = CONTROL_CHARS.sub(lambda m: f"\\x{ord(m.group()):02x}", line)
    return line if len(line) <= MAX_WIDTH else line[:MAX_WIDTH] + "..."


def lines_of(data: bytes) -> list[str]:
    """The text lines of `data`, split at newlines only; each keeps its newline, a last line without one stays bare."""
    parts = data.decode("utf-8", "backslashreplace").split("\n")
    lines = [part + "\n" for part in parts[:-1]]
    if parts[-1]:
        lines.append(parts[-1])
    return lines


def show_diff(want: bytes, got: bytes, want_name: str, got_name: str) -> list[str]:
    """A unified diff of two outputs, cut to MAX_DIFF_LINES lines; a missing final newline is marked as `diff` does."""
    diff = list(difflib.unified_diff(lines_of(want), lines_of(got), want_name, got_name, n=1, lineterm=""))
    if not diff:
        return ["the outputs differ in bytes that a text diff cannot show"]
    shown = diff[:2]
    for line in diff[2:]:
        if line.startswith("@@"):
            shown.append(line)
        elif line.endswith("\n"):
            shown.append(tidy(line[:-1]))
        else:
            shown.extend([tidy(line), "\\ No newline at end of file"])
    if len(shown) > MAX_DIFF_LINES:
        shown = shown[:MAX_DIFF_LINES - 1] + [f"... {len(shown) - MAX_DIFF_LINES + 1} more diff lines"]
    return shown


def output_tail(data: bytes, label: str = "stderr") -> list[str]:
    """The last MAX_TAIL_LINES lines of a command's output, under a heading that names what the output is."""
    text = data.decode("utf-8", "backslashreplace").rstrip()
    if not text:
        return [f"{label} was empty"]
    lines = text.split("\n")[-MAX_TAIL_LINES:]
    return [f"{label} (last {len(lines)} lines):", *[tidy(line) for line in lines]]


def outcome(r: Run, what: str, timeout: float) -> str:
    if r.code is None:
        return f"{what} timed out after {timeout:g}s"
    if r.code < 0:
        return f"{what} was killed by signal {-r.code}"
    return f"{what} exited with status {r.code}"


# ---- the checks

def run_cpython(case: Case, opts: Options) -> Run:
    """The case's program under CPython, run the same way for every kind that runs CPython."""
    # Only a case with sibling modules needs its own directory on sys.path; every other case must not see its
    # neighbors. A `contracts` import is found through PYTHONPATH (see cpython_env).
    flags = ["-s", "-B"] if case.kind == "modules" else ["-s", "-B", "-P"]
    return run([sys.executable, *flags, "-X", "utf8", str(case.program)], case.program.parent,
               cpython_env(opts.shim_dir), opts.timeout)


def check_program(case: Case, opts: Options) -> list[str]:
    """CPython's output must equal the expectation, and `pastalean run` must print the same."""
    want = case.expected.read_bytes()
    if not want:
        return [f"{case.expected.name} is empty; a case must print something"]
    py = run_cpython(case, opts)
    if py.code != 0:
        return [outcome(py, "CPython", opts.timeout), *output_tail(py.err)]
    if py.out != want:
        return [f"CPython's output differs from {case.expected.name}",
                *show_diff(want, py.out, case.expected.name, "CPython")]
    heap = ["--heap"] if case.kind == "heap" else []
    got = run([*opts.pastalean, "run", *heap, str(case.program)], ROOT, pastalean_env(), opts.timeout)
    problems: list[str] = []
    if got.code != 0:
        problems.append(outcome(got, "pastalean run", opts.timeout))
    if got.out != py.out:
        if got.code != 0 and not got.out:
            problems.append("pastalean printed nothing")
        else:
            problems.append("pastalean's output differs from CPython's")
            problems += show_diff(py.out, got.out, "CPython", "pastalean")
    if got.code != 0 or (problems and got.err.strip()):
        problems += output_tail(got.err)
    return problems


def check_reject(case: Case, opts: Options) -> list[str]:
    """`pastalean translate --strict` must exit with a status above zero, and its standard error must contain the line
    of the `.error` file. A command that timed out or died from a signal has not rejected anything."""
    needle, problem = needle_of(case.expected)
    if problem:
        return [problem]
    r = run([*opts.pastalean, "translate", str(case.program), "--strict", "--no-check"], ROOT, pastalean_env(),
            opts.timeout)
    if r.code is None or r.code < 0:
        return [outcome(r, "pastalean translate", opts.timeout), *output_tail(r.err)]
    if r.code == 0:
        return [f"translated without an error; expected a rejection with {needle!r} on stderr"]
    if needle not in r.err.decode("utf-8", "replace"):
        return [f"{outcome(r, 'pastalean translate', opts.timeout)}, but its stderr does not contain {needle!r}",
                *output_tail(r.err)]
    return []


def needle_of(path: Path) -> tuple[str, str]:
    """The one non-blank line of an `.error` file, stripped, with an empty problem; or "" and what is wrong."""
    lines = [line.strip() for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    if len(lines) == 1:
        return lines[0], ""
    held = f"{len(lines)} non-blank lines" if lines else "nothing but whitespace"
    return "", f"{path.name} holds {held}; it must hold one line, the text that stderr must contain"


def check_abort(case: Case, opts: Options) -> list[str]:
    """CPython must run the program to completion with status zero. Then `pastalean run` must exit with a status above
    zero, and its standard error must contain the line of the `.error` file. A command that timed out or died from a
    signal has not refused anything, and standard output is not compared."""
    needle, problem = needle_of(case.expected)
    if problem:
        return [problem]
    py = run_cpython(case, opts)
    if py.code != 0:
        return [f"{outcome(py, 'CPython', opts.timeout)}; an abort case's program must finish under CPython",
                *output_tail(py.err)]
    r = run([*opts.pastalean, "run", str(case.program)], ROOT, pastalean_env(), opts.timeout)
    if r.code is None or r.code < 0:
        return [outcome(r, "pastalean run", opts.timeout), *output_tail(r.err)]
    if r.code == 0:
        return [f"{outcome(r, 'pastalean run', opts.timeout)}; expected a status above zero with {needle!r} on stderr"]
    if needle not in r.err.decode("utf-8", "replace"):
        return [f"{outcome(r, 'pastalean run', opts.timeout)}, but its stderr does not contain {needle!r}",
                *output_tail(r.err)]
    return []


def check(case: Case, opts: Options) -> list[str]:
    """Run one case: the problems found, or an empty list when it passes. A half-written case always fails."""
    if case.kind == "broken":
        return [case.note]
    try:
        check_case = {"reject": check_reject, "abort": check_abort}.get(case.kind, check_program)
        return check_case(case, opts)
    except Exception as e:  # noqa: BLE001 - one failing case must not hide the others
        return [f"harness error: {type(e).__name__}: {e}"]


def parse_args(argv: list[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Differential fidelity checks of pastalean against CPython.")
    parser.add_argument("--filter", default="", metavar="TEXT",
                        help="only cases whose name contains TEXT (a half-written case is always reported)")
    parser.add_argument("--jobs", type=int, default=4, metavar="N", help="cases run at once (default 4)")
    parser.add_argument("--timeout", type=float, default=900.0, metavar="SECONDS",
                        help="limit for each command, in seconds (default 900)")
    parser.add_argument("--list", action="store_true", help="print the case names and exit")
    parser.add_argument("--pastalean", default="uv run pastalean", metavar="CMD",
                        help="command that starts pastalean (default 'uv run pastalean')")
    args = parser.parse_args(argv)
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    try:
        args.pastalean = shlex.split(args.pastalean)
    except ValueError as e:
        parser.error(f"--pastalean: {e}")
    if not args.pastalean:
        parser.error("--pastalean must not be empty")
    return args


def run_cases(cases: list[Case], opts: Options, jobs: int) -> int:
    """Run the cases `jobs` at a time, report them in order, and return the exit status."""
    passed = failed = 0
    pool = ThreadPoolExecutor(max_workers=jobs)
    try:
        for case, problems in zip(cases, pool.map(lambda c: check(c, opts), cases)):
            if problems:
                failed += 1
                print(f"FAIL {case.name}")
                for line in problems:
                    print(f"     {line}")
            else:
                passed += 1
                print(f"ok   {case.name}")
            sys.stdout.flush()
    except BaseException as stop:  # a closed output pipe must stop the commands too
        _stopping.set()
        pool.shutdown(wait=False, cancel_futures=True)
        kill_live()
        if isinstance(stop, KeyboardInterrupt):
            return 130
        raise
    pool.shutdown()
    print(f"RESULT: {passed} passed, {failed} failed, {passed + failed} total")
    return 0 if failed == 0 else 1


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    cases = [case for case in discover() if case.kind == "broken" or args.filter in case.name]
    if args.list:
        for case in cases:
            print(case.name)
            if case.kind == "broken":
                print(f"warning: {case.note}", file=sys.stderr)
        return 0
    if not cases:
        print("no fidelity cases found" + (f" matching {args.filter!r}" if args.filter else ""))
        print("RESULT: 0 passed, 0 failed, 0 total")
        return 1
    with tempfile.TemporaryDirectory(prefix="fidelity-contracts-") as shim_dir:
        shutil.copyfile(CONTRACT_MARKERS, Path(shim_dir) / "contracts.py")
        return run_cases(cases, Options(args.pastalean, args.timeout, Path(shim_dir)), args.jobs)


def stop_on_signal(signum, frame) -> None:
    """SIGTERM, as a timeout wrapper sends it, and SIGHUP or SIGQUIT, as a closed terminal or Ctrl-\\ sends them,
    take the same path as Ctrl-C, so the commands started here die too. A second one while stopping does nothing."""
    if not _stopping.is_set():
        raise KeyboardInterrupt


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, stop_on_signal)
    for signum in (signal.SIGHUP, signal.SIGQUIT):
        if signal.getsignal(signum) is not signal.SIG_IGN:  # a caller that ignores it, such as nohup, keeps that
            signal.signal(signum, stop_on_signal)
    raise SystemExit(main())

"""Self-checks of tests/test_fidelity.py. Each check copies the harness and the contract markers into a scratch
repository root, plants cases there, runs the copy with a stand-in for pastalean, and compares what it reports. No
Lean backend and no pastalean are needed.

Run with `uv run python tests/test_fidelity_harness.py [--harness PATH]`. With PATH, that copy of the harness is
checked instead of tests/test_fidelity.py.
"""

from __future__ import annotations

import argparse
import os
import resource
import shlex
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MARKERS = ROOT / "src" / "transpile" / "contract_passta.py"
HARNESS = Path(__file__).resolve().parent / "test_fidelity.py"
REFUSAL = "error: refused by the stand-in"
PIDFILE = "FIDELITY_SELF_CHECK_PIDFILE"

# The stand-in for pastalean: `translate` echoes the program on stdout, a program whose first line is
# `# stand-in: refuse` is refused on stderr, and `run` otherwise runs the program under CPython.
STAND_IN = f"""\
import subprocess
import sys

verb, *rest = sys.argv[1:]
program = next(arg for arg in rest if not arg.startswith("--"))
with open(program, encoding="utf-8") as f:
    source = f.read()
if verb == "translate":
    sys.stdout.write(source)
if source.startswith("# stand-in: refuse"):
    print({REFUSAL!r}, file=sys.stderr)
    sys.exit(1)
if verb == "run":
    sys.exit(subprocess.run([sys.executable, "-s", "-B", "-P", "-X", "utf8", program]).returncode)
"""

AGREES = {
    "example_scripts/fidelity/agrees.py": 'print("the program prints this line")\n',
    "example_scripts/fidelity/agrees.expected": "the program prints this line\n",
}
DISAGREES = {
    "example_scripts/fidelity/disagrees.py": 'print("the program prints this line")\n',
    "example_scripts/fidelity/disagrees.expected": "a different line than the program prints\n",
}
MISPLACED = {
    "example_scripts/fidelity/no_expectation.py": 'print("no expectation")\n',
    "tests/fidelity_reject/orphan.error": f"{REFUSAL}\n",
    "tests/fidelity_reject/topic/nested_reject.py": '# stand-in: refuse\nprint("never translated")\n',
    "tests/fidelity_reject/topic/nested_reject.error": f"{REFUSAL}\n",
    "tests/fidelity_reject/topic/notes.md": "Notes are not cases.\n",
    "tests/fidelity_reject/_drafts/draft.py": '# stand-in: refuse\nprint("parked")\n',
    "tests/fidelity_reject/_drafts/draft.error": f"{REFUSAL}\n",
    "tests/fidelity_abort/topic/nested_abort.py": '# stand-in: refuse\nprint("never run")\n',
    "tests/fidelity_abort/topic/nested_abort.error": f"{REFUSAL}\n",
    "tests/fidelity_modules/loose_case.py": 'print("a modules case belongs in a directory")\n',
    "tests/fidelity_modules/loose_case.expected": "a modules case belongs in a directory\n",
    "tests/fidelity_modules/.keep": "",
    "tests/fidelity_modules/_parked/main.py": 'print("parked")\n',
    "tests/fidelity_modules/_parked/expected.txt": "parked\n",
    "example_scripts/heap/misnamed.py": 'print("misnamed")\n',
    "example_scripts/heap/misnamed.expect": "misnamed\n",
    "example_scripts/heap/misnamed.expected.txt": "misnamed\n",
    "example_scripts/heap/lonely.py": 'print("lonely")\n',
    "example_scripts/heap/lonely.lean": "-- the translator's output\n",
}
ABORTS = {
    "tests/fidelity_abort/cpython_also_fails.py":
        '# stand-in: refuse\nraise ValueError("this program fails under CPython too")\n',
    "tests/fidelity_abort/cpython_also_fails.error": f"{REFUSAL}\n",
    "tests/fidelity_abort/refused_cleanly.py": '# stand-in: refuse\nprint("CPython finishes this program")\n',
    "tests/fidelity_abort/refused_cleanly.error": f"{REFUSAL}\n",
}
NEEDLES = {
    "tests/fidelity_reject/needle_only_in_program.py":
        '# stand-in: refuse\ndef label() -> str:\n    return "a phrase the refusal never prints"\n',
    "tests/fidelity_reject/needle_only_in_program.error": "a phrase the refusal never prints\n",
    "tests/fidelity_reject/refused.py": '# stand-in: refuse\nprint("anything")\n',
    "tests/fidelity_reject/refused.error": f"{REFUSAL}\n",
    "tests/fidelity_abort/two_line_error.py": '# stand-in: refuse\nprint("CPython finishes this program")\n',
    "tests/fidelity_abort/two_line_error.error": f"{REFUSAL}\na second line that a first-line reading never sees\n",
}
CONTRACTS_FOUND = {
    "example_scripts/fidelity/contracts_found.py":
        'import importlib.util\n\nprint(importlib.util.find_spec("contracts") is not None)\n',
    "example_scripts/fidelity/contracts_found.expected": "True\n",
}


def sleeper(seconds: int) -> str:
    """A planted program that writes its pid where the check reads it, sleeps, then prints `woke`."""
    return (f"import os\nimport time\n\nwith open(os.environ[{PIDFILE!r}], 'w', encoding='utf-8') as f:\n"
            f"    f.write(str(os.getpid()))\ntime.sleep({seconds})\nprint('woke')\n")


def check(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def expect(lines: list[str], want: list[str]) -> None:
    """`lines` must equal `want`; the message names the first line that differs."""
    if lines != want:
        at = next((i for i, (a, b) in enumerate(zip(lines, want)) if a != b), min(len(lines), len(want)))
        got = lines[at] if at < len(lines) else "<end of output>"
        wanted = want[at] if at < len(want) else "<end of output>"
        raise AssertionError(f"line {at + 1} reads {got!r}, expected {wanted!r}")


def clean_env(**extra: str) -> dict[str, str]:
    """The caller's environment without its PYTHON* variables, plus `extra`."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env.update(extra)
    return env


def make_root(base: Path, files: dict[str, str]) -> Path:
    """A scratch repository root under `base` with the harness, the contract markers and `files`; the stand-in sits
    beside it."""
    root = base / "root"
    planted = {"tests/test_fidelity.py": HARNESS.read_text(encoding="utf-8"),
               "src/transpile/contract_passta.py": MARKERS.read_text(encoding="utf-8"), **files}
    for name, text in planted.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
    (base / "stand_in.py").write_text(STAND_IN, encoding="utf-8")
    return root.resolve()


def harness_cmd(base: Path, root: Path) -> list[str]:
    stand_in = shlex.join([sys.executable, "-I", "-B", str(base / "stand_in.py")])
    return [sys.executable, "-B", str(root / "tests" / "test_fidelity.py"), "--jobs", "2", "--timeout", "120",
            "--pastalean", stand_in]


def run_harness(files: dict[str, str], env: dict[str, str] | None = None) -> tuple[int, list[str]]:
    """Run the harness copy to its end: its exit status and the lines of its standard output."""
    with tempfile.TemporaryDirectory(prefix="fidelity-self-check-") as tmp:
        root = make_root(Path(tmp), files)
        r = subprocess.run(harness_cmd(Path(tmp), root), cwd=root, env=env or clean_env(), stdin=subprocess.DEVNULL,
                           capture_output=True, text=True, timeout=300)
    return r.returncode, r.stdout.splitlines()


def report(lines: list[str]) -> list[str]:
    """The lines that name a case or give the totals."""
    return [line for line in lines if line.startswith(("ok   ", "FAIL ", "RESULT:"))]


def read_pid(pidfile: Path) -> int:
    try:
        return int(pidfile.read_text(encoding="utf-8"))
    except (FileNotFoundError, ValueError):
        return 0


def ours(pid: int, root: Path) -> bool:
    """Whether `pid` is a live process working inside the scratch root; without /proc, whether it is alive."""
    if not Path("/proc/self/cwd").exists():
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return False
        return True
    try:
        cwd = Path(os.readlink(f"/proc/{pid}/cwd"))
    except OSError:
        return False
    return cwd == root or root in cwd.parents


def wait_for(condition, seconds: float) -> bool:
    deadline = time.monotonic() + seconds
    while not condition():
        if time.monotonic() > deadline:
            return False
        time.sleep(0.1)
    return True


def start_harness(base: Path, root: Path, pidfile: Path, stdout, ignore_hup: bool = False) -> subprocess.Popen:
    """The harness copy in its own session, with SIGHUP and SIGQUIT at their defaults (or SIGHUP ignored, as nohup
    leaves it) and no core dumps."""
    def child_setup() -> None:
        signal.signal(signal.SIGHUP, signal.SIG_IGN if ignore_hup else signal.SIG_DFL)
        signal.signal(signal.SIGQUIT, signal.SIG_DFL)
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

    return subprocess.Popen(harness_cmd(base, root), cwd=root, env=clean_env(**{PIDFILE: str(pidfile)}),
                            stdin=subprocess.DEVNULL, stdout=stdout, stderr=subprocess.DEVNULL,
                            start_new_session=True, preexec_fn=child_setup)


def stop_leftovers(harness: subprocess.Popen, pidfile: Path, root: Path) -> None:
    """Kill what a failed check leaves: the harness's group while it is unreaped, and the planted program's group
    while that program still works inside the scratch root."""
    if harness.poll() is None:
        try:
            os.killpg(harness.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    pid = read_pid(pidfile)
    if pid and ours(pid, root):
        try:
            group = os.getpgid(pid)
            if group != os.getpgrp():
                os.killpg(group, signal.SIGKILL)
        except ProcessLookupError:
            pass
    harness.wait(timeout=30)


def test_agreeing_case_passes():
    code, out = run_harness(AGREES)
    expect(out, ["ok   example_scripts/fidelity/agrees", "RESULT: 1 passed, 0 failed, 1 total"])
    check(code == 0, f"exit status {code}")


def test_planted_failure_is_reported():
    code, out = run_harness({**AGREES, **DISAGREES})
    expect(out, ["ok   example_scripts/fidelity/agrees",
                 "FAIL example_scripts/fidelity/disagrees",
                 "     CPython's output differs from disagrees.expected",
                 "     --- disagrees.expected",
                 "     +++ CPython",
                 "     @@ -1 +1 @@",
                 "     -a different line than the program prints",
                 "     +the program prints this line",
                 "RESULT: 1 passed, 1 failed, 2 total"])
    check(code == 1, f"exit status {code}")


def test_misplaced_cases_fail_the_run():
    code, out = run_harness({**AGREES, **MISPLACED})
    in_subdirectory = "is in a subdirectory; the cases of"
    loose = "is not in a case directory (one holding main.py and expected.txt)"
    expect(out, ["ok   example_scripts/fidelity/agrees",
                 "FAIL example_scripts/fidelity/no_expectation",
                 "     no_expectation.py has no no_expectation.expected beside it",
                 "FAIL example_scripts/heap/misnamed.expect",
                 "     misnamed.expect is beside misnamed.py, which has no misnamed.expected",
                 "FAIL example_scripts/heap/misnamed.expected.txt",
                 "     misnamed.expected.txt is beside misnamed.py, which has no misnamed.expected",
                 "FAIL tests/fidelity_abort/topic/nested_abort.error",
                 f"     nested_abort.error {in_subdirectory} tests/fidelity_abort sit directly in it",
                 "FAIL tests/fidelity_abort/topic/nested_abort.py",
                 f"     nested_abort.py {in_subdirectory} tests/fidelity_abort sit directly in it",
                 "FAIL tests/fidelity_modules/loose_case.expected",
                 f"     loose_case.expected {loose}",
                 "FAIL tests/fidelity_modules/loose_case.py",
                 f"     loose_case.py {loose}",
                 "FAIL tests/fidelity_reject/orphan",
                 "     orphan.error has no orphan.py beside it",
                 "FAIL tests/fidelity_reject/topic/nested_reject.error",
                 f"     nested_reject.error {in_subdirectory} tests/fidelity_reject sit directly in it",
                 "FAIL tests/fidelity_reject/topic/nested_reject.py",
                 f"     nested_reject.py {in_subdirectory} tests/fidelity_reject sit directly in it",
                 "RESULT: 1 passed, 10 failed, 11 total"])
    check(code == 1, f"exit status {code}")


def test_abort_case_needs_cpython_to_finish():
    code, out = run_harness(ABORTS)
    expect(report(out), ["FAIL tests/fidelity_abort/cpython_also_fails",
                         "ok   tests/fidelity_abort/refused_cleanly",
                         "RESULT: 1 passed, 1 failed, 2 total"])
    problem = "     CPython exited with status 1; an abort case's program must finish under CPython"
    check(problem in out, f"no line {problem!r}")
    check(code == 1, f"exit status {code}")


def test_error_needle_is_one_line_read_on_stderr():
    code, out = run_harness(NEEDLES)
    expect(out, ["FAIL tests/fidelity_abort/two_line_error",
                 "     two_line_error.error holds 2 non-blank lines; it must hold one line, the text that stderr must "
                 "contain",
                 "FAIL tests/fidelity_reject/needle_only_in_program",
                 "     pastalean translate exited with status 1, but its stderr does not contain "
                 "'a phrase the refusal never prints'",
                 "     stderr (last 1 lines):",
                 f"     {REFUSAL}",
                 "ok   tests/fidelity_reject/refused",
                 "RESULT: 1 passed, 2 failed, 3 total"])
    check(code == 1, f"exit status {code}")


def test_contracts_resolve_without_an_import_statement():
    with tempfile.TemporaryDirectory(prefix="fidelity-self-check-path-") as path:
        Path(path, "contracts.py").write_text("", encoding="utf-8")
        code, out = run_harness(CONTRACTS_FOUND, env=clean_env(PYTHONPATH=path))
    expect(out, ["ok   example_scripts/fidelity/contracts_found", "RESULT: 1 passed, 0 failed, 1 total"])
    check(code == 0, f"exit status {code}")


def stops_on(sig: signal.Signals) -> None:
    with tempfile.TemporaryDirectory(prefix="fidelity-self-check-") as tmp:
        base = Path(tmp)
        root = make_root(base, {"example_scripts/fidelity/sleeps.py": sleeper(60),
                                "example_scripts/fidelity/sleeps.expected": "woke\n"})
        pidfile = base / "pid"
        harness = start_harness(base, root, pidfile, subprocess.DEVNULL)
        try:
            check(wait_for(lambda: read_pid(pidfile) > 0, 30), "the planted program did not start within 30 s")
            pid = read_pid(pidfile)
            os.kill(harness.pid, sig)
            check(wait_for(lambda: harness.poll() is not None, 30), f"{sig.name}: the harness still runs after 30 s")
            check(wait_for(lambda: not ours(pid, root), 5),
                  f"{sig.name}: the harness ended with status {harness.returncode} and left pid {pid} running")
            check(harness.returncode == 130, f"{sig.name}: exit status {harness.returncode}, expected 130")
        finally:
            stop_leftovers(harness, pidfile, root)


def test_sigterm_stops_the_commands():
    stops_on(signal.SIGTERM)


def test_sighup_stops_the_commands():
    stops_on(signal.SIGHUP)


def test_sigquit_stops_the_commands():
    stops_on(signal.SIGQUIT)


def test_closed_output_stops_the_commands():
    with tempfile.TemporaryDirectory(prefix="fidelity-self-check-") as tmp:
        base = Path(tmp)
        root = make_root(base, {**AGREES, "example_scripts/fidelity/sleeps.py": sleeper(60),
                                "example_scripts/fidelity/sleeps.expected": "woke\n"})
        pidfile = base / "pid"
        harness = start_harness(base, root, pidfile, subprocess.PIPE)
        harness.stdout.close()  # no reader: the harness's first line meets a closed pipe
        try:
            check(wait_for(lambda: harness.poll() is not None, 30),
                  "the harness still runs 30 s after its standard output closed")
            pid = read_pid(pidfile)
            check(not pid or wait_for(lambda: not ours(pid, root), 5), f"pid {pid} outlived the harness")
            check(harness.returncode != 0, f"exit status {harness.returncode}")
        finally:
            stop_leftovers(harness, pidfile, root)


def test_ignored_sighup_stays_ignored():
    with tempfile.TemporaryDirectory(prefix="fidelity-self-check-") as tmp:
        base = Path(tmp)
        root = make_root(base, {"example_scripts/fidelity/naps.py": sleeper(3),
                                "example_scripts/fidelity/naps.expected": "woke\n"})
        pidfile = base / "pid"
        harness = start_harness(base, root, pidfile, subprocess.PIPE, ignore_hup=True)
        try:
            check(wait_for(lambda: read_pid(pidfile) > 0, 30), "the planted program did not start within 30 s")
            os.kill(harness.pid, signal.SIGHUP)
            out, _ = harness.communicate(timeout=60)
            expect(out.decode().splitlines(),
                   ["ok   example_scripts/fidelity/naps", "RESULT: 1 passed, 0 failed, 1 total"])
            check(harness.returncode == 0, f"exit status {harness.returncode}")
        finally:
            stop_leftovers(harness, pidfile, root)


def main(argv: list[str] | None = None) -> int:
    global HARNESS
    parser = argparse.ArgumentParser(description="Self-checks of tests/test_fidelity.py.")
    parser.add_argument("--harness", metavar="PATH", help="check this copy of test_fidelity.py instead")
    args = parser.parse_args(argv)
    if args.harness:
        HARNESS = Path(args.harness).resolve()
    failures = 0
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                fn()
                print(f"ok   {name}")
            except AssertionError as e:
                failures += 1
                print(f"FAIL {name}: {e}")
            sys.stdout.flush()
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())

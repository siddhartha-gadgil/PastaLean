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

With `--warm`, the cases under `example_scripts/fidelity` do not start Lean per case. Their programs are translated
in one `pastalean batch --mode run` (one warm backend, the translation `pastalean run` makes), and each program's
`main` runs in a `palc eval --framed` process that boots Mathlib once (`PALC/PastaCheck.lean`); the other kinds keep
their own commands. A program that ends that process, which loses the output it buffered, runs again as its own
`pastalean run`, and a note under the case says so, with the end of what palc wrote on stderr; so does a program whose
reply the end of palc's output cuts short. A reply of palc that arrives but cannot be read fails the case. When batch
exits twice in a row before it finishes a program, the next program is translated alone; if batch exits on that one
too, the backend is taken to be broken, and those three programs and the ones it has not translated run as their own
`pastalean run`, each with a note. So do the programs of a batch that finished them all but wrote no summary.

`--shard I/N` runs the I-th of N slices of every kind. `--planted` adds the cases under
`tests/fidelity_planted`, whose expectations are wrong on purpose: such a case must fail, with CPython and pastalean
agreeing with each other and both differing from the expectation, and the run fails if one does not, or if there is
none. A planted case that fails so is reported as `XFAIL`, one that does not as `FAIL`.

Run with `uv run python tests/test_fidelity.py [--filter TEXT] [--jobs N] [--timeout SECONDS] [--pastalean CMD]
[--list] [--shard I/N] [--planted] [--warm [--palc CMD] [--warm-jobs N] [--boot-timeout SECONDS] [--warm-restart N]
[--translate-chunk N] [--warm-rss FILE]]`.
"""

from __future__ import annotations

import argparse
import collections
import difflib
import json
import os
import queue
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SINGLE_DIR = ROOT / "example_scripts" / "fidelity"
HEAP_DIR = ROOT / "example_scripts" / "heap"
MODULES_DIR = ROOT / "tests" / "fidelity_modules"
REJECT_DIR = ROOT / "tests" / "fidelity_reject"
ABORT_DIR = ROOT / "tests" / "fidelity_abort"
PLANTED_DIR = ROOT / "tests" / "fidelity_planted"
CONTRACT_MARKERS = ROOT / "src" / "transpile" / "contract_passta.py"  # imports only typing
WARM_KINDS = ("single", "planted")  # the kinds `--warm` runs through `palc eval --framed`

MAX_DIFF_LINES = 20
MAX_TAIL_LINES = 15
MAX_WIDTH = 200
CONTROL_CHARS = re.compile(r"[\x00-\x08\x0b-\x1f\x7f]")


@dataclass(frozen=True)
class Case:
    name: str       # repo-relative path without its suffix: what --filter matches and --list prints
    kind: str       # "single", "heap", "modules", "reject", "abort" or "planted"; "broken" for a half-written case
    program: Path   # the program to run, or to translate for a "reject" case; the path at fault when "broken"
    expected: Path  # CPython's stdout for it; for a "reject" or "abort" case, text its error output must contain
    note: str = ""  # when "broken": what is missing


@dataclass
class Run:
    code: int | None  # exit status; None when the command was killed at the timeout
    out: bytes
    err: bytes
    cold: str = ""    # from the warm runner: why the verdict must come from the program's own `pastalean run`


@dataclass(frozen=True)
class Options:
    pastalean: list[str]  # the command that starts pastalean
    timeout: float        # limit for each command, in seconds
    shim_dir: Path        # holds contracts.py; it is the PYTHONPATH of every CPython run
    slots: threading.Semaphore  # --jobs slots; each per-case pastalean command holds one (run_command)
    warm: "WarmRunner | None" = None  # runs the WARM_KINDS cases when given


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


def discover_planted() -> list[Case]:
    """The planted cases: `tests/fidelity_planted/<name>.py` with a deliberately wrong `<name>.expected` beside it."""
    return find_pairs(PLANTED_DIR, "planted", ".expected", nested=False, need_expected=True)


def shard_of(cases: list[Case], index: int, count: int) -> list[Case]:
    """The `index`-th (from 1) of `count` slices: every kind is dealt round-robin in name order, so each slice holds
    about the same mix. A half-written case is in every slice, since it fails any run."""
    picked: set[str] = set()
    for kind in sorted({c.kind for c in cases} - {"broken"}):
        picked.update(c.name for c in [c for c in cases if c.kind == kind][index - 1::count])
    return [c for c in cases if c.kind == "broken" or c.name in picked]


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


def run_paced(cmd: list[str], cwd: Path, env: dict[str, str], timeout: float, progress) -> Run:
    """As `run`, except that `timeout` limits how long the command may go without progress: its clock starts again
    whenever a line the command prints on stdout makes `progress(line)` true."""
    if _stopping.is_set():
        return Run(130, b"", b"interrupted")
    try:
        proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, start_new_session=True)
    except OSError as e:
        return Run(127, b"", f"cannot start {cmd[0]}: {e}".encode())
    with _live_lock:
        _live.add(proc)
    if _stopping.is_set():
        kill_group(proc)
    lines: queue.Queue[bytes | None] = queue.Queue()
    out: list[bytes] = []
    err: list[bytes] = []

    def read_out() -> None:
        try:
            for line in proc.stdout:
                lines.put(line)
        except (OSError, ValueError):
            pass
        finally:
            lines.put(None)

    def read_err() -> None:
        try:
            err.append(proc.stderr.read())
        except (OSError, ValueError):
            pass

    readers = [threading.Thread(target=read_out, daemon=True), threading.Thread(target=read_err, daemon=True)]
    for reader in readers:
        reader.start()
    code = None
    try:
        deadline = time.monotonic() + timeout
        while True:
            try:
                line = lines.get(timeout=max(0.0, deadline - time.monotonic()))
            except queue.Empty:
                break
            if line is None:  # stdout closed: the command is ending
                try:
                    code = proc.wait(timeout=max(0.0, deadline - time.monotonic()))
                except subprocess.TimeoutExpired:
                    pass
                break
            out.append(line)
            if progress(line):
                deadline = time.monotonic() + timeout
    finally:
        kill_group(proc)
        try:
            proc.wait(timeout=30)
        except subprocess.TimeoutExpired:
            pass
        for reader in readers:
            reader.join(timeout=30)
        with _live_lock:
            _live.discard(proc)
    return Run(code, b"".join(out), b"".join(err))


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


# ---- the warm evaluator (--warm)

# Starts a command under the memory cap every Lean process PastaLean starts gets (src/refute/limits.py), without a
# preexec_fn, which is not safe in a process with threads.
CAPPED_EXEC = ("import os, sys; sys.path.insert(0, sys.argv[1]); import limits; limits.apply_memory_cap(); "
               "os.execvp(sys.argv[2], sys.argv[2:])")


@dataclass
class Frame:
    """One reply of `palc eval --framed` (PALC/PastaCheck.lean)."""
    status: str     # "ok" (main returned), "exception" (main threw), "elab" (did not elaborate), "eval" (no main)
    out: bytes      # what the program printed on stdout
    err: bytes      # what it printed on stderr through Lean's streams
    msgs: bytes     # the elaboration messages, which `lean --run` prints on stdout before the program runs
    detail: bytes   # the exception, or why there was nothing to run


class BootState:
    """What the palc processes of one run share: whether any of them has booted, and the boot failure after which none
    is tried again."""

    def __init__(self) -> None:
        self.booted = False
        self.failure: str | None = None


class PalcEval:
    """One `palc eval --framed` process: it boots Mathlib once and then runs programs one at a time. A program that
    does not finish in time, that ends the process, or whose reply cannot be read costs a restart, not the run. A
    boot fails when palc exits or takes longer than `boot_timeout`. When the run's first boot fails, or a later boot
    fails twice in a row, no palc is booted again: every program after it fails at once with its reason. A later boot
    that fails once is tried again, after the workers already waiting to boot."""

    READY = b"===PACEVAL-READY==="
    BEGIN = b"===PACEVAL-BEGIN==="
    END = b"===PACEVAL-END===\n"
    _boot_lock = threading.Lock()  # concurrent Mathlib imports contend, so workers boot one at a time

    def __init__(self, palc: list[str], timeout: float, boot_timeout: float, restart_every: int, record,
                 boots: BootState):
        self.cmd = [sys.executable, "-I", "-c", CAPPED_EXEC, str(ROOT / "src" / "refute"), *palc, "eval", "--framed"]
        self.env = {**os.environ, "LEAN_BACKTRACE": "0"}
        self.timeout = timeout
        self.boot_timeout = boot_timeout
        self.restart_every = restart_every
        self.record = record    # called with (case name, pid, seconds, status) after each program and boot
        self.boots = boots
        self.booted = False     # whether this worker has booted palc before, so that its next boot is a restart
        self.proc: subprocess.Popen | None = None
        self.pid = 0            # palc's own process id, from its ready line
        self.frames: queue.Queue | None = None
        self.evals = 0
        self._err_lock = threading.Lock()
        self._err: collections.deque[bytes] = collections.deque(maxlen=MAX_TAIL_LINES)
        self._err_reader: threading.Thread | None = None

    def _read_frames(self, proc: subprocess.Popen, frames: queue.Queue) -> None:
        """Reader thread: ("ready", pid), then ("frame", Frame) per program, ("garbled", line) for a header or end
        line that arrived but is not one, and None when the output ends. A reply that the end of the output cuts
        short, in its header, body or end line, is not garbled: palc closed its output, so only the None follows."""
        f = proc.stdout
        try:
            while True:
                line = f.readline()
                if not line:
                    return
                if line.startswith(self.READY):
                    fields = line.split()
                    frames.put(("ready", int(fields[1]) if len(fields) > 1 and fields[1].isdigit() else 0))
                    break
            while True:
                head = f.readline()
                if not head.endswith(b"\n"):  # a pipe gives a line without its newline only at the end
                    return
                fields = head.split()
                if len(fields) != 6 or fields[0] != self.BEGIN or not all(p.isdigit() for p in fields[2:]):
                    frames.put(("garbled", head[:MAX_WIDTH]))
                    return
                sizes = [int(p) for p in fields[2:]]
                body = f.read(sum(sizes))
                if len(body) != sum(sizes):
                    return
                end = f.readline()
                if not end.endswith(b"\n"):
                    return
                if end != self.END:
                    frames.put(("garbled", end[:MAX_WIDTH]))
                    return
                pieces, at = [], 0
                for size in sizes:
                    pieces.append(body[at:at + size])
                    at += size
                frames.put(("frame", Frame(fields[1].decode("ascii", "replace"), *pieces)))
        except (OSError, ValueError):
            return
        finally:
            frames.put(None)

    def _read_stderr(self, proc: subprocess.Popen) -> None:
        """Reader thread: keep the last lines palc wrote on stderr (a Lean panic goes there, not to the program's
        captured stderr)."""
        try:
            for line in proc.stderr:
                with self._err_lock:
                    self._err.append(line)
        except (OSError, ValueError):
            pass

    def _stderr(self) -> bytes:
        with self._err_lock:
            lines, self._err = b"".join(self._err), collections.deque(maxlen=MAX_TAIL_LINES)
        return lines

    def stop(self) -> int | None:
        """End the process and its group; its exit status, or None when there was none to end."""
        proc, self.proc, self.frames = self.proc, None, None
        if proc is None:
            return None
        kill_group(proc)
        try:
            code = proc.wait(timeout=30)
        except subprocess.TimeoutExpired:
            code = None
        with _live_lock:
            _live.discard(proc)
        return code

    def _ended(self) -> str:
        """How the process ended once its output closed while it ran a program. It gets a moment to exit on its own
        first, so a status this reports is the process's own, never that of the kill `stop` sends."""
        try:
            code = self.proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            code = None
        self.stop()
        if code is None:
            return ("palc eval closed its output while running the program and was stopped when it had not exited 5s "
                    "later")
        if code < 0:
            return f"palc eval was killed by signal {-code} while running the program"
        return f"palc eval exited with status {code} while running the program"

    def _final_stderr(self) -> bytes:
        """The last lines palc wrote on stderr, once the process has been stopped and its reader has read them all."""
        if self._err_reader is not None:
            self._err_reader.join(timeout=5)
        return self._stderr()

    def _start(self) -> str | None:
        """Boot palc: None once it is ready, otherwise what went wrong. When the run's first boot fails, none is tried
        again. A boot that fails after palc has booted in this run is tried once more, and if that fails too, none is
        tried again. The boot lock is let go between the two, so a worker already waiting to boot is not held up by
        a retry that hangs: CPython's lock passes itself to a thread that has waited over a millisecond."""
        first = None
        while True:
            with PalcEval._boot_lock:
                if _stopping.is_set():
                    return "interrupted"
                if self.boots.failure is not None:
                    return f"not run: palc eval failed to boot earlier in this run ({self.boots.failure})"
                problem = self._boot()
                if problem is None:
                    self.boots.booted = self.booted = True
                    return None
                if first is None and self.boots.booted:
                    first = problem
                    continue
                if first is not None:
                    what = "a restart" if self.booted else "a boot"
                    problem = f"{what} failed twice in a row: first: {first}; retry: {problem}"
                if not _stopping.is_set():
                    self.boots.failure = problem
                return problem

    def _boot(self) -> str | None:
        started = time.monotonic()
        try:
            proc = subprocess.Popen(self.cmd, cwd=ROOT, env=self.env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                    stderr=subprocess.PIPE, start_new_session=True)
        except OSError as e:
            return f"cannot start {self.cmd[0]}: {e}"
        with _live_lock:
            _live.add(proc)
        self.proc, self.frames, self.evals = proc, queue.Queue(), 0
        threading.Thread(target=self._read_frames, args=(proc, self.frames), daemon=True).start()
        self._err_reader = threading.Thread(target=self._read_stderr, args=(proc,), daemon=True)
        self._err_reader.start()
        try:
            first = self.frames.get(timeout=self.boot_timeout)
        except queue.Empty:
            self.stop()
            return f"palc eval did not boot within {self.boot_timeout:g}s"
        if first is None or first[0] != "ready":
            code = self.stop()
            self._err_reader.join(timeout=5)  # the process has ended, so its stderr is closed
            tail = self._stderr().decode("utf-8", "backslashreplace").strip()
            return f"palc eval exited with status {code} while booting" + (f": {tail}" if tail else "")
        self.pid = first[1]
        self.record("<boot>", self.pid, time.monotonic() - started, "ready")
        return None

    def run(self, lean: Path, name: str) -> Run:
        """Run the program in `lean` (a generated program with a root `main`) as `pastalean run` would."""
        if _stopping.is_set():
            return Run(130, b"", b"interrupted")
        if self.proc is not None and self.restart_every and self.evals >= self.restart_every:
            self.stop()  # a long-lived Lean process slows as its heartbeat budget and memory grow
        if self.proc is None or self.proc.poll() is not None:
            self.stop()
            problem = self._start()
            if problem:
                return Run(1, b"", problem.encode() + b"\n")
        self.evals += 1
        self._stderr()
        reset_peak(self.pid)
        started = time.monotonic()
        try:
            self.proc.stdin.write(str(lean).encode() + b"\n")
            self.proc.stdin.flush()
        except OSError:
            return Run(1, b"", f"palc eval exited with status {self.stop()} before it read the program\n".encode())
        try:
            item = self.frames.get(timeout=self.timeout)
        except queue.Empty:
            self.record(name, self.pid, time.monotonic() - started, "timeout")
            self.stop()
            return Run(None, b"", self._stderr())
        if item is None:
            status = "ended"
        elif item[0] != "frame":
            status = "garbled"
        else:
            status = item[1].status
        self.record(name, self.pid, time.monotonic() - started, status)
        if status == "ended":  # the program ended the process, and its buffered output went with it
            ended = self._ended()
            return Run(1, b"", self._final_stderr(), cold=ended)
        if status == "garbled":  # palc is still running but its replies can no longer be read
            self.stop()
            what = item[1].decode("utf-8", "backslashreplace").strip()
            problem = f"palc eval sent a reply that cannot be read ({what}), so it was stopped\n"
            return Run(1, b"", self._final_stderr() + problem.encode())
        frame, panics = item[1], self._stderr()
        if frame.status == "ok":
            return Run(0, frame.msgs + frame.out, frame.err + panics)
        if frame.status == "exception":
            return Run(1, frame.msgs + frame.out, frame.err + panics + b"uncaught exception: " + frame.detail + b"\n")
        return Run(1, frame.msgs, frame.err + panics + frame.detail + b"\n")


def reset_peak(pid: int) -> None:
    """Reset the process's peak resident size to its current one (Linux), so the next read covers one program."""
    if pid:
        try:
            Path(f"/proc/{pid}/clear_refs").write_bytes(b"5")
        except OSError:
            pass


RESIDENT_FIELDS = ("VmHWM", "VmRSS", "RssAnon", "RssFile")  # peak, now, and now split into private and file pages


def resident_kib(pid: int) -> list[str]:
    """The process's RESIDENT_FIELDS in KiB (Linux), "-" for any that cannot be read."""
    found: dict[str, str] = {}
    try:
        for line in Path(f"/proc/{pid}/status").read_text(encoding="ascii", errors="replace").splitlines():
            key, _, value = line.partition(":")
            if key in RESIDENT_FIELDS and value.split():
                found[key] = value.split()[0]
    except OSError:
        pass
    return [found.get(key, "-") for key in RESIDENT_FIELDS]


BATCH_STATUSES = ("ok", "degraded", "convert_fail", "compile_fail")  # what `pastalean batch` prints per program


def batch_line_path(line: bytes) -> Path | None:
    """The program a `<status>  <path>` line of `pastalean batch` reports as finished, or None for another line.
    Batch runs in ROOT, so a relative path is relative to it."""
    status, _, path = line.decode("utf-8", "replace").strip().partition("  ")
    if status not in BATCH_STATUSES or not path.strip():
        return None
    try:
        return (ROOT / path.strip()).resolve()
    except (OSError, ValueError):
        return None


def read_summary(path: Path) -> dict[Path, dict] | None:
    """The records of a `pastalean batch` summary by program, or None when there is no summary to read. Batch runs
    in ROOT, so a relative path in it is relative to it."""
    try:
        files = json.loads(path.read_text(encoding="utf-8"))["files"]
        return {(ROOT / rec["file"]).resolve(): rec for rec in files}
    except (OSError, ValueError, KeyError, TypeError):
        return None


class WarmRunner:
    """Translates the warm cases' programs with `pastalean batch --mode run`, one warm backend per chunk, and runs
    each program's `main` in a pool of `palc eval --framed` processes."""

    def __init__(self, palc: list[str], workers: int, timeout: float, boot_timeout: float, restart_every: int,
                 scratch: Path, rss_log: Path | None):
        self.scratch = scratch
        self.lean: dict[str, Path | Run] = {}
        self.batches = 0
        self.notes: dict[str, list[str]] = {}  # by case name: why its verdict comes from a cold `pastalean run`
        self.rss_log = rss_log
        self._rss_lock = threading.Lock()
        if rss_log is not None:
            columns = "\t".join(f"{key.lower()}_kib" for key in RESIDENT_FIELDS)
            rss_log.write_text(f"case\tpid\t{columns}\tseconds\tstatus\n", encoding="utf-8")
        self.pool: queue.Queue[PalcEval] = queue.Queue()
        boots = BootState()
        self.all = [PalcEval(palc, timeout, boot_timeout, restart_every, self._record, boots) for _ in range(workers)]
        for worker in self.all:
            self.pool.put(worker)

    def _record(self, name: str, pid: int, seconds: float, status: str) -> None:
        if self.rss_log is None:
            return
        sizes = "\t".join(resident_kib(pid))
        with self._rss_lock, self.rss_log.open("a", encoding="utf-8") as f:
            f.write(f"{name}\t{pid}\t{sizes}\t{seconds:.2f}\t{status}\n")

    def translate(self, cases: list[Case], pastalean: list[str], timeout: float, chunk: int) -> None:
        """Translate every program as `pastalean run` does (`--mode run`, with the root `main` alias it adds, which
        `--root-main` asks batch for), `chunk` programs per backend. A program that does not translate gets the
        failure `pastalean run` would report.

        Each program has `timeout` seconds from the end of the one before it (the first, from the start of batch),
        as a cold `pastalean run` has for it, read from the lines batch prints as it finishes each program. A batch
        that times out or ends without its summary fails only the program it was on; the others of its chunk are
        translated again. One that finishes every program of its chunk and then ends without its summary takes their
        Lean with it, so each of them runs as its own `pastalean run`. When batch exits twice in a row before it
        finishes any program, the next program is translated alone. If batch finishes it, the two programs it exited
        on were the trouble, as when neighboring programs crash the translator on one feature, and translation goes
        on. If batch exits on it too, which is what a backend that cannot start does, the backend is taken to be
        broken: those three programs and the ones left are not translated, and each runs as its own `pastalean run`.
        A batch that times out does not count toward that, so two neighboring programs that hang cost only
        themselves."""
        pending, exits, blamed = list(cases), 0, []
        while pending:
            size = 1 if exits == 2 else chunk
            part, pending = pending[:size], pending[size:]
            summary = self.scratch / f"batch-{self.batches:04d}.json"
            self.batches += 1
            wanted = {c.program.resolve() for c in part}
            finished: set[Path] = set()

            def progress(line: bytes) -> bool:
                path = batch_line_path(line)
                if path in wanted:
                    finished.add(path)
                    return True
                return False

            r = run_paced([*pastalean, "batch", *(str(c.program) for c in part), "--mode", "run", "--emit-lean",
                           "--root-main", "--summary", str(summary)], ROOT, pastalean_env(), timeout, progress)
            records = read_summary(summary)
            if records is not None:
                exits, blamed = 0, []
                for case in part:
                    self._take(case, records.get(case.program.resolve()))
                continue
            done = [c for c in part if c.program.resolve() in finished]
            rest = [c for c in part if c.program.resolve() not in finished]
            why, tail = outcome(r, "pastalean batch", timeout), output_tail(r.err, "pastalean batch's stderr")
            if done or r.code is None:
                exits, blamed = 0, []
            else:
                exits += 1
            if exits == 3:
                self._cold(blamed + rest + pending, "not translated warm: pastalean batch exited three times in a row "
                                                    "before it finished any program, the third time given one program "
                                                    f"alone ({why})")
                return
            if not rest:  # batch finished them all, so it can translate them, but their Lean went with its summary
                self._cold(part, f"not translated warm: its translation was lost, as {why} without writing its "
                                 "summary")
                continue
            self._fail(rest[:1], [f"{why} before it finished this program", *tail])
            if exits:
                blamed.append(rest[0])
            pending = done + rest[1:] + pending

    def _take(self, case: Case, rec: dict | None) -> None:
        """Keep the translation of `case` from its summary record, or the failure that record reports."""
        if rec is None:
            self.lean[case.name] = Run(1, b"", b"pastalean batch left this program out of its summary\n")
        elif not isinstance(rec.get("lean"), str):
            self.lean[case.name] = Run(1, b"", f"error: {rec.get('error', 'translation failed')}\n".encode())
        else:
            path = self.scratch / f"program-{len(self.lean):04d}.lean"
            path.write_text(rec["lean"], encoding="utf-8")
            self.lean[case.name] = path

    def _fail(self, cases: list[Case], lines: list[str]) -> None:
        for case in cases:
            self.lean[case.name] = Run(1, b"", "\n".join(lines).encode() + b"\n")

    def _cold(self, cases: list[Case], why: str) -> None:
        for case in cases:
            self.lean[case.name] = Run(1, b"", b"", cold=why)

    def runs_in_palc(self, case: Case) -> bool:
        """Whether the case's program has a translation to run in palc, rather than a failure or a cold run."""
        return case.kind in WARM_KINDS and isinstance(self.lean.get(case.name), Path)

    def run(self, case: Case) -> Run:
        lean = self.lean.get(case.name)
        if lean is None:
            return Run(1, b"", b"the program was not translated\n")
        if isinstance(lean, Run):
            return lean
        worker = self.pool.get()
        try:
            return worker.run(lean, case.name)
        finally:
            self.pool.put(worker)

    def close(self) -> None:
        for worker in self.all:
            worker.stop()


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


def run_pastalean(case: Case, opts: Options) -> Run:
    """The case's program as `pastalean run` runs it: through the warm evaluator when there is one for its kind,
    otherwise as a command of its own. A program that ends the evaluator's process (`IO.Process.exit`, as a refusal
    of the runtime does) takes its buffered output with it, so it is run again as a command of its own; the note that
    says so carries the end of what palc wrote on stderr, where a Lean panic or the memory cap shows. A program that
    `pastalean batch` gave up on translating runs as a command of its own too."""
    if opts.warm is not None and case.kind in WARM_KINDS:
        got = opts.warm.run(case)
        if not got.cold:
            return got
        palc_err = output_tail(got.err, "palc eval's stderr") if got.err.strip() else []
        opts.warm.notes[case.name] = [f"note: {got.cold}; this verdict is from a cold `pastalean run`", *palc_err]
    heap = ["--heap"] if case.kind == "heap" else []
    return run_command(["run", *heap, str(case.program)], opts)


def run_command(args: list[str], opts: Options) -> Run:
    """A pastalean command of one case's own, outside the warm evaluator. At most --jobs of them run at once, from
    whichever pool's thread: the cold re-run of a program that ended palc runs on a warm thread."""
    with opts.slots:
        return run([*opts.pastalean, *args], ROOT, pastalean_env(), opts.timeout)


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
    got = run_pastalean(case, opts)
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
    r = run_command(["translate", str(case.program), "--strict", "--no-check"], opts)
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
    r = run_command(["run", str(case.program)], opts)
    if r.code is None or r.code < 0:
        return [outcome(r, "pastalean run", opts.timeout), *output_tail(r.err)]
    if r.code == 0:
        return [f"{outcome(r, 'pastalean run', opts.timeout)}; expected a status above zero with {needle!r} on stderr"]
    if needle not in r.err.decode("utf-8", "replace"):
        return [f"{outcome(r, 'pastalean run', opts.timeout)}, but its stderr does not contain {needle!r}",
                *output_tail(r.err)]
    return []


def check_planted(case: Case, opts: Options) -> tuple[bool, list[str]]:
    """A planted case's expectation is wrong on purpose. It fails as planted when CPython and `pastalean run` both
    run cleanly, print the same, and that output differs from the expectation: the comparison that guards every
    real case then names the planted difference. Returns whether it failed so, and what the comparison reported."""
    want = case.expected.read_bytes()
    if not want:
        return False, [f"{case.expected.name} is empty; a case must print something"]
    py = run_cpython(case, opts)
    if py.code != 0:
        return False, [outcome(py, "CPython", opts.timeout), *output_tail(py.err)]
    if py.out == want:
        return False, [f"CPython prints {case.expected.name} exactly; a planted expectation must be wrong"]
    got = run_pastalean(case, opts)
    if got.code != 0:
        return False, [outcome(got, "pastalean run", opts.timeout), *output_tail(got.err)]
    if got.out != py.out:
        return False, ["pastalean's output differs from CPython's, so the planted difference is not the only one",
                       *show_diff(py.out, got.out, "CPython", "pastalean")]
    return True, [f"pastalean's output differs from {case.expected.name}",
                  *show_diff(want, got.out, case.expected.name, "pastalean")]


def check(case: Case, opts: Options) -> list[str]:
    """Run one case: the problems found, or an empty list when it passes. A half-written case always fails."""
    if case.kind == "broken":
        return [case.note]
    try:
        check_case = {"reject": check_reject, "abort": check_abort}.get(case.kind, check_program)
        return check_case(case, opts)
    except Exception as e:  # noqa: BLE001 - one failing case must not hide the others
        return [f"harness error: {type(e).__name__}: {e}"]


def verdict(case: Case, opts: Options) -> tuple[bool, list[str]]:
    """Whether the case did what it must (a real case passes, a planted one fails as planted), and the lines to show."""
    if case.kind != "planted":
        problems = check(case, opts)
        good, lines = not problems, problems
    else:
        try:
            good, lines = check_planted(case, opts)
        except Exception as e:  # noqa: BLE001
            good, lines = False, [f"harness error: {type(e).__name__}: {e}"]
    note = opts.warm.notes.get(case.name, []) if opts.warm is not None else []
    return good, [*note, *lines]


def parse_args(argv: list[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Differential fidelity checks of pastalean against CPython.")
    parser.add_argument("--filter", default="", metavar="TEXT",
                        help="only cases whose name contains TEXT (a half-written case is always reported)")
    parser.add_argument("--jobs", type=int, default=4, metavar="N",
                        help="cases run at once (default 4); with --warm, the cases whose programs do not run in palc "
                             "(a warm case whose program was not translated warm included), which run beside the warm "
                             "ones. At most N per-case pastalean commands run at once, a warm case's cold re-run "
                             "included")
    parser.add_argument("--timeout", type=float, default=900.0, metavar="SECONDS",
                        help="limit for each command, in seconds (default 900)")
    parser.add_argument("--list", action="store_true", help="print the case names and exit")
    parser.add_argument("--pastalean", default="uv run pastalean", metavar="CMD",
                        help="command that starts pastalean (default 'uv run pastalean')")
    parser.add_argument("--shard", default=None, metavar="I/N",
                        help="run the I-th of N slices of the cases (each kind dealt round-robin in name order)")
    parser.add_argument("--planted", action="store_true",
                        help="add the planted cases of tests/fidelity_planted, each of which must fail as planted")
    parser.add_argument("--warm", action="store_true",
                        help="run the example_scripts/fidelity programs in warm `palc eval --framed` processes")
    parser.add_argument("--palc", default="lake exe palc", metavar="CMD",
                        help="with --warm, the command that starts palc (default 'lake exe palc')")
    parser.add_argument("--warm-jobs", type=int, default=1, metavar="N",
                        help="with --warm, palc processes at once, each holding its own Mathlib, and so warm cases "
                             "run at once (default 1)")
    parser.add_argument("--boot-timeout", type=float, default=300.0, metavar="SECONDS",
                        help="with --warm, limit for booting a palc process, in seconds; after the first boot of the "
                             "run fails or runs out of time, or a later boot does twice in a row, no palc process is "
                             "started again (default 300)")
    parser.add_argument("--warm-restart", type=int, default=400, metavar="N",
                        help="with --warm, restart a palc process after N programs; 0 never (default 400)")
    parser.add_argument("--translate-chunk", type=int, default=64, metavar="N",
                        help="with --warm, programs per `pastalean batch` translation (default 64)")
    parser.add_argument("--warm-rss", default=None, metavar="FILE",
                        help="with --warm, write the resident size of each program's palc process (Linux: its peak "
                             "while the program ran, and its private and file pages after) to FILE as tab-separated "
                             "rows")
    args = parser.parse_args(argv)
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    if args.warm_jobs < 1:
        parser.error("--warm-jobs must be at least 1")
    if args.boot_timeout <= 0:
        parser.error("--boot-timeout must be positive")
    if args.warm_restart < 0:
        parser.error("--warm-restart must not be negative")
    if args.translate_chunk < 1:
        parser.error("--translate-chunk must be at least 1")
    if args.shard is not None:
        index, _, count = args.shard.partition("/")
        if not (index.isdigit() and count.isdigit() and 1 <= int(index) <= int(count)):
            parser.error("--shard must be I/N with 1 <= I <= N")
        args.shard = (int(index), int(count))
    for flag in ("pastalean", "palc"):
        try:
            setattr(args, flag, shlex.split(getattr(args, flag)))
        except ValueError as e:
            parser.error(f"--{flag}: {e}")
        if not getattr(args, flag):
            parser.error(f"--{flag} must not be empty")
    return args


def run_cases(cases: list[Case], opts: Options, jobs: int, warm_jobs: int = 1) -> int:
    """Run the cases, report them in order, and return the exit status: zero when every real case passes and every
    planted case fails as planted. With a warm evaluator, the cases whose programs run in palc run `warm_jobs` at a
    time and the others `jobs` at a time beside them, so a cold case does not wait behind the warm ones; a warm case
    whose program was not translated warm is a cold case here. Otherwise all run `jobs` at a time. Either way,
    `opts.slots` keeps the per-case pastalean commands to `jobs` at once (see run_command)."""
    passed = failed = planted = planted_ok = 0
    cold = ThreadPoolExecutor(max_workers=jobs)
    warm = ThreadPoolExecutor(max_workers=warm_jobs) if opts.warm is not None else cold
    pools = [cold] if warm is cold else [cold, warm]
    try:
        in_palc = opts.warm.runs_in_palc if opts.warm is not None else lambda case: False
        futures = [(warm if in_palc(case) else cold).submit(verdict, case, opts) for case in cases]
        for case, future in zip(cases, futures):
            good, lines = future.result()
            if case.kind == "planted":
                planted += 1
                planted_ok += good
                if good:
                    print(f"XFAIL {case.name} (planted: failed as required)")
                else:
                    print(f"FAIL {case.name} (planted: it did not fail for the planted difference)")
            elif good:
                passed += 1
                print(f"ok   {case.name}")
            else:
                failed += 1
                print(f"FAIL {case.name}")
            for line in lines:
                print(f"     {line}")
            sys.stdout.flush()
    except BaseException as stop:  # a closed output pipe must stop the commands too
        _stopping.set()
        for pool in pools:
            pool.shutdown(wait=False, cancel_futures=True)
        kill_live()
        if isinstance(stop, KeyboardInterrupt):
            return 130
        raise
    for pool in pools:
        pool.shutdown()
    summary = f"RESULT: {passed} passed, {failed} failed, {passed + failed} total"
    if planted:
        summary += f"; planted: {planted_ok} of {planted} failed as planted"
    print(summary)
    return 0 if failed == 0 and planted_ok == planted else 1


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    cases = [case for case in discover() if case.kind == "broken" or args.filter in case.name]
    if args.shard is not None:
        cases = shard_of(cases, *args.shard)
    if args.planted:
        planted = discover_planted()
        if not planted:
            print(f"no planted case found in {rel(PLANTED_DIR)}; --planted needs one to prove the checks can fail")
            return 1
        cases = sorted(cases + planted, key=lambda c: c.name)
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
    slots = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory(prefix="fidelity-contracts-") as shim_dir:
        shutil.copyfile(CONTRACT_MARKERS, Path(shim_dir) / "contracts.py")
        if not args.warm:
            return run_cases(cases, Options(args.pastalean, args.timeout, Path(shim_dir), slots), args.jobs)
        with tempfile.TemporaryDirectory(prefix="fidelity-warm-") as scratch:
            rss = Path(args.warm_rss).resolve() if args.warm_rss else None
            warm = WarmRunner(args.palc, args.warm_jobs, args.timeout, args.boot_timeout, args.warm_restart,
                              Path(scratch), rss)
            try:
                try:
                    warm.translate([c for c in cases if c.kind in WARM_KINDS], args.pastalean, args.timeout,
                                   args.translate_chunk)
                except KeyboardInterrupt:
                    _stopping.set()
                    kill_live()
                    return 130
                return run_cases(cases, Options(args.pastalean, args.timeout, Path(shim_dir), slots, warm), args.jobs,
                                 args.warm_jobs)
            finally:
                warm.close()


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

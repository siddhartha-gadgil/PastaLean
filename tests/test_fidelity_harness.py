"""Self-checks of tests/test_fidelity.py. Each check copies the harness and the contract markers into a scratch
repository root, plants cases there, runs the copy with a stand-in for pastalean, and compares what it reports. No
Lean backend is needed, and the copy runs without site-packages (`-S`), so it cannot import an installed pastalean.
One check runs this repository's `pastalean batch` (src/main.py) with a stand-in translation session against the
harness's readers of batch's output, so these checks need that pastalean importable, as `uv run` makes it.

Run with `uv run python tests/test_fidelity_harness.py [--harness PATH]`. With PATH, that copy of the harness is
checked instead of tests/test_fidelity.py.
"""

from __future__ import annotations

import argparse
import contextlib
import importlib.util
import io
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
LIMITS = ROOT / "src" / "refute" / "limits.py"
HARNESS = Path(__file__).resolve().parent / "test_fidelity.py"
REFUSAL = "error: refused by the stand-in"
ABORT = "error: stopped by the stand-in runtime"
PIDFILE = "FIDELITY_SELF_CHECK_PIDFILE"
EVENTS = "FIDELITY_SELF_CHECK_EVENTS"  # the stand-ins add a line here as batch or palc starts, as run starts and ends
BATCH = "FIDELITY_SELF_CHECK_BATCH"    # "fails": the stand-in batch exits before it translates anything
# What the stand-in palc does instead of booting: "fails" or "hangs" each time, "fails at start 2" on its second start
# in the run only, "fails from start 2" on every start after the first; "starts A B ..." does A on its first start in
# the run, B on its second and so on, each one of "ok", "slow" (boots after a second), "fails" or "hangs", and "ok"
# after the list.
PALC_BOOT = "FIDELITY_SELF_CHECK_PALC_BOOT"
SIGNAL = "FIDELITY_SELF_CHECK_SIGNAL"  # a file `translate` makes for `# stand-in: signal`; `palc waits` waits for it

# The stand-in for pastalean: `translate` echoes the program on stdout, a program whose first line is
# `# stand-in: refuse` is refused on stderr, and `run` otherwise runs the program under CPython (two seconds late
# for a program holding `# stand-in: run takes 2s`), adding a line as it starts and ends. `batch` writes the
# summary `--warm` reads, with each program's own source as its "Lean", and prints a line as it finishes each
# program, as `pastalean batch` does; it gives each path relative to the directory it runs in, as `pastalean batch`
# reports a path it was given that way. It never finishes a program holding `# stand-in: batch hangs`, it exits with
# status 3 when it reaches one holding `# stand-in: batch crashes`, and when one of its programs holds
# `# stand-in: batch stalls before its summary` it finishes them all but never writes the summary. It refuses a
# command without `--mode run`, `--emit-lean` and `--root-main`, which the harness relies on: the translation
# `pastalean run` makes, the Lean in the summary, and the root `main` that lets palc run it.
STAND_IN = f"""\
import json
import os
import subprocess
import sys
import time

verb, *rest = sys.argv[1:]
if verb == "batch":
    if os.environ.get({EVENTS!r}):
        with open(os.environ[{EVENTS!r}], "a", encoding="utf-8") as f:
            f.write("batch\\n")
    if os.environ.get({BATCH!r}) == "fails":
        print("the stand-in batch cannot start", file=sys.stderr)
        sys.exit(2)
    missing = [flag for flag in ("--emit-lean", "--root-main") if flag not in rest]
    if "--mode" not in rest or rest[rest.index("--mode") + 1] != "run":
        missing.append("--mode run")
    if missing:
        print(f"the stand-in batch refuses a command without {{' '.join(missing)}}", file=sys.stderr)
        sys.exit(64)
    summary = rest[rest.index("--summary") + 1]
    values = {{rest[i + 1] for i, arg in enumerate(rest) if arg in ("--mode", "--summary")}}
    records, stalls = [], False
    for program in [arg for arg in rest if not arg.startswith("--") and arg not in values]:
        with open(program, encoding="utf-8") as f:
            source = f.read()
        if "# stand-in: batch hangs" in source:
            time.sleep(600)
        if "# stand-in: batch crashes" in source:
            print("the stand-in batch crashed", file=sys.stderr)
            sys.exit(3)
        stalls = stalls or "# stand-in: batch stalls before its summary" in source
        if source.startswith("# stand-in: refuse"):
            records.append({{"file": os.path.relpath(program), "status": "convert_fail", "error": {REFUSAL!r}}})
        else:
            records.append({{"file": os.path.relpath(program), "status": "ok", "lean": source}})
        print(f"{{records[-1]['status']:>13}}  {{os.path.relpath(program)}}", flush=True)
    if stalls:
        time.sleep(600)
    with open(summary, "w", encoding="utf-8") as f:
        json.dump({{"files": records}}, f)
    sys.exit(0)
program = next(arg for arg in rest if not arg.startswith("--"))
with open(program, encoding="utf-8") as f:
    source = f.read()
if verb == "translate" and "# stand-in: signal" in source:
    open(os.environ[{SIGNAL!r}], "w").close()
if verb == "translate":
    sys.stdout.write(source)
if source.startswith("# stand-in: refuse"):
    print({REFUSAL!r}, file=sys.stderr)
    sys.exit(1)
if verb == "run" and "# stand-in: aborts" in source:
    print({ABORT!r}, file=sys.stderr)
    sys.exit(1)
if verb == "run":
    if os.environ.get({EVENTS!r}):
        with open(os.environ[{EVENTS!r}], "a", encoding="utf-8") as f:
            f.write("run starts\\n")
    if "# stand-in: run takes 2s" in source:
        time.sleep(2)
    code = subprocess.run([sys.executable, "-s", "-B", "-P", "-X", "utf8", program]).returncode
    if os.environ.get({EVENTS!r}):
        with open(os.environ[{EVENTS!r}], "a", encoding="utf-8") as f:
            f.write("run ends\\n")
    sys.exit(code)
"""

# The stand-in for `palc eval --framed`: the "Lean" it is handed is the program's source, which it runs under CPython
# and answers in the frame format of PALC/PastaCheck.lean. A program holding `# stand-in: palc adds` gets an extra
# line on stdout, one holding `# stand-in: palc hangs` never gets an answer, and one holding `# stand-in: palc dies`,
# `# stand-in: palc exits 0` or `# stand-in: aborts` ends the process with status 3, 0 or 1 and no answer, as
# `IO.Process.exit` ends palc while the program's output is still in its buffers; `palc dies` writes a line on
# stderr first. For one holding `# stand-in: palc ends in its header`, `... in its body` or `... before its end line`,
# palc writes a line on stderr and its reply up to there, and exits with status 3. One holding
# `# stand-in: palc garbles` gets a line on stderr and a reply that is not a frame, one holding
# `# stand-in: palc sends a wrong end line` a frame whose last line is not the end line, and the process goes on.
# `pastalean run` (the stand-in above) refuses a program holding `# stand-in: aborts` on stderr, as the runtime's own
# refusal does.
STAND_IN_PALC = f"""\
import os
import subprocess
import sys
import time

start = 0
if os.environ.get({EVENTS!r}):
    with open(os.environ[{EVENTS!r}], "a", encoding="utf-8") as f:
        f.write("palc\\n")
    with open(os.environ[{EVENTS!r}], encoding="utf-8") as f:
        start = f.read().splitlines().count("palc")
boot = os.environ.get({PALC_BOOT!r}, "")
if boot.startswith("starts "):
    plan = boot.split()[1:]
    boot = plan[start - 1] if 1 <= start <= len(plan) else "ok"
if boot == "fails" or (boot == "fails at start 2" and start == 2) or (boot == "fails from start 2" and start >= 2):
    print("the stand-in palc cannot boot", file=sys.stderr)
    sys.exit(4)
if boot == "hangs":
    time.sleep(600)
if boot == "slow":
    time.sleep(1)
out = sys.stdout.buffer
out.write(b"booting\\n===PACEVAL-READY=== %d\\n" % os.getpid())
out.flush()
for line in sys.stdin.buffer:
    path = line.decode().strip()
    with open(path, encoding="utf-8") as f:
        source = f.read()
    if "# stand-in: palc hangs" in source:
        time.sleep(600)
    if "# stand-in: palc dies" in source:
        print("the stand-in palc dies", file=sys.stderr, flush=True)
        sys.exit(3)
    if "# stand-in: palc garbles" in source:
        print("the stand-in palc garbles", file=sys.stderr, flush=True)
        out.write(b"not a frame header\\n")
        out.flush()
        continue
    if "# stand-in: palc exits 0" in source:
        sys.exit(0)
    if "# stand-in: aborts" in source:
        sys.exit(1)
    for _ in range(600 if "# stand-in: palc waits" in source else 0):
        if os.path.exists(os.environ[{SIGNAL!r}]):
            break
        time.sleep(0.1)
    r = subprocess.run([sys.executable, "-s", "-B", "-X", "utf8", path], capture_output=True)
    stdout = r.stdout + (b"an extra line\\n" if "# stand-in: palc adds" in source else b"")
    status, detail = (b"ok", b"") if r.returncode == 0 else (b"exception", b"exit %d" % r.returncode)
    head = b"===PACEVAL-BEGIN=== %s %d %d 0 %d\\n" % (status, len(stdout), len(r.stderr), len(detail))
    body = stdout + r.stderr + detail
    for when, sent in (("in its header", head[:10]), ("in its body", head + body[:1]),
                       ("before its end line", head + body)):
        if f"# stand-in: palc ends {{when}}" in source:
            print(f"the stand-in palc ends {{when}}", file=sys.stderr, flush=True)
            out.write(sent)
            out.flush()
            sys.exit(3)
    end = b"not the end line\\n" if "# stand-in: palc sends a wrong end line" in source else b"===PACEVAL-END===\\n"
    out.write(head + body + end)
    out.flush()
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
WARM = {
    "example_scripts/fidelity/warm_agrees.py": 'print("a line", end="")\nprint(" without a newline")\n',
    "example_scripts/fidelity/warm_agrees.expected": "a line without a newline\n",
    "example_scripts/fidelity/warm_adds.py": '# stand-in: palc adds\nprint("one line")\n',
    "example_scripts/fidelity/warm_adds.expected": "one line\n",
    "example_scripts/fidelity/warm_refused.py": '# stand-in: refuse\nprint("never run")\n',
    "example_scripts/fidelity/warm_refused.expected": "never run\n",
    "tests/fidelity_reject/refused.py": '# stand-in: refuse\nprint("anything")\n',
    "tests/fidelity_reject/refused.error": f"{REFUSAL}\n",
}
STALLS = {
    "example_scripts/fidelity/stall_1_hangs.py": '# stand-in: palc hangs\nprint("never answered")\n',
    "example_scripts/fidelity/stall_1_hangs.expected": "never answered\n",
    "example_scripts/fidelity/stall_2_dies.py": '# stand-in: palc dies\nprint("never answered")\n',
    "example_scripts/fidelity/stall_2_dies.expected": "never answered\n",
    "example_scripts/fidelity/stall_3_after.py": 'print("answered after two restarts")\n',
    "example_scripts/fidelity/stall_3_after.expected": "answered after two restarts\n",
}
BESIDE = {
    "example_scripts/fidelity/waits_for_a_cold_case.py": '# stand-in: palc waits\nprint("waited")\n',
    "example_scripts/fidelity/waits_for_a_cold_case.expected": "waited\n",
    "tests/fidelity_reject/signals.py": '# stand-in: refuse\n# stand-in: signal\nprint("anything")\n',
    "tests/fidelity_reject/signals.error": f"{REFUSAL}\n",
}
COLD_NOTE = ("     note: palc eval exited with status {} while running the program; this verdict is from a cold "
             "`pastalean run`")
TWO_ENDS = {
    f"example_scripts/fidelity/ends_{i}.{ext}": text for i in "ab" for ext, text in
    [("py", f'# stand-in: palc exits 0\n# stand-in: run takes 2s\nprint("{i}")\n'), ("expected", f"{i}\n")]
}
GARBLED = {
    "example_scripts/fidelity/garbled.py": '# stand-in: palc garbles\nprint("never answered")\n',
    "example_scripts/fidelity/garbled.expected": "never answered\n",
    "example_scripts/fidelity/garbled_next.py": 'print("answered by a new palc")\n',
    "example_scripts/fidelity/garbled_next.expected": "answered by a new palc\n",
}
# Replies that palc's exit cuts short: in the header line, in the body, and before the end line.
CUT_SHORT = {
    f"example_scripts/fidelity/cut_{name}.{ext}": text for name, when in
    [("in_header", "in its header"), ("in_body", "in its body"), ("before_end", "before its end line")]
    for ext, text in [("py", f'# stand-in: palc ends {when}\nprint("{name}")\n'), ("expected", f"{name}\n")]
}
WRONG_END = {
    "example_scripts/fidelity/wrong_end.py": '# stand-in: palc sends a wrong end line\nprint("never answered")\n',
    "example_scripts/fidelity/wrong_end.expected": "never answered\n",
    "example_scripts/fidelity/wrong_end_next.py": 'print("answered by a new palc")\n',
    "example_scripts/fidelity/wrong_end_next.expected": "answered by a new palc\n",
}
ENDS_PALC = {
    "example_scripts/fidelity/ends_with_status_0.py": '# stand-in: palc exits 0\nprint("printed before the exit")\n',
    "example_scripts/fidelity/ends_with_status_0.expected": "printed before the exit\n",
    "example_scripts/fidelity/ends_with_a_refusal.py": '# stand-in: aborts\nprint("CPython finishes this program")\n',
    "example_scripts/fidelity/ends_with_a_refusal.expected": "CPython finishes this program\n",
}
CHUNK_STALLS = {
    "example_scripts/fidelity/chunk_1.py": 'print("one")\n',
    "example_scripts/fidelity/chunk_1.expected": "one\n",
    "example_scripts/fidelity/chunk_2_hangs.py": '# stand-in: batch hangs\nprint("two")\n',
    "example_scripts/fidelity/chunk_2_hangs.expected": "two\n",
    "example_scripts/fidelity/chunk_3.py": 'print("three")\n',
    "example_scripts/fidelity/chunk_3.expected": "three\n",
    "example_scripts/fidelity/chunk_4.py": 'print("four")\n',
    "example_scripts/fidelity/chunk_4.expected": "four\n",
}
# With chunks of 2: batch 1 crashes on lost_1, batch 2 finishes lost_2 and lost_3 but stalls before its summary,
# batch 3 crashes on lost_4, and batch 4 translates lost_5 and lost_6.
SUMMARY_LOST = {
    "example_scripts/fidelity/lost_1_crashes.py": '# stand-in: batch crashes\nprint("one")\n',
    "example_scripts/fidelity/lost_2.py": 'print("two")\n',
    "example_scripts/fidelity/lost_3_stalls.py": '# stand-in: batch stalls before its summary\nprint("three")\n',
    "example_scripts/fidelity/lost_4_crashes.py": '# stand-in: batch crashes\nprint("four")\n',
    "example_scripts/fidelity/lost_5.py": 'print("five")\n',
    "example_scripts/fidelity/lost_6.py": 'print("six")\n',
    **{f"example_scripts/fidelity/lost_{i}{tag}.expected": f"{word}\n" for i, tag, word in
       [(1, "_crashes", "one"), (2, "", "two"), (3, "_stalls", "three"), (4, "_crashes", "four"), (5, "", "five"),
        (6, "", "six")]},
}
# Neighbors that share a feature which crashes, or hangs, the translator, and two programs after them.
FEATURE_CRASHES = {
    **{f"example_scripts/fidelity/feature_{i}_crashes.py": f'# stand-in: batch crashes\nprint("{i}")\n'
       for i in (1, 2)},
    **{f"example_scripts/fidelity/feature_{i}_crashes.expected": f"{i}\n" for i in (1, 2)},
    **{f"example_scripts/fidelity/feature_{i}.py": f'print("{i}")\n' for i in (3, 4)},
    **{f"example_scripts/fidelity/feature_{i}.expected": f"{i}\n" for i in (3, 4)},
}
FEATURE_HANGS = {name.replace("crashes", "hangs"): text.replace("batch crashes", "batch hangs")
                 for name, text in FEATURE_CRASHES.items()}
SLOW_FOUR = {**{f"example_scripts/fidelity/slow_{i}.py": f'# stand-in: run takes 2s\nprint("{i}")\n' for i in range(4)},
             **{f"example_scripts/fidelity/slow_{i}.expected": f"{i}\n" for i in range(4)}}
WARM_THREE = {**{f"example_scripts/fidelity/w{i}.py": f'print("{i}")\n' for i in range(3)},
              **{f"example_scripts/fidelity/w{i}.expected": f"{i}\n" for i in range(3)},
              "tests/fidelity_reject/refused.py": '# stand-in: refuse\nprint("anything")\n',
              "tests/fidelity_reject/refused.error": f"{REFUSAL}\n"}
PLANTED = {
    "tests/fidelity_planted/wrong.py": 'print("the program prints this line")\n',
    "tests/fidelity_planted/wrong.expected": "the planted expectation\n",
}
PLANTED_RIGHT = {
    "tests/fidelity_planted/right.py": 'print("the program prints this line")\n',
    "tests/fidelity_planted/right.expected": "the program prints this line\n",
}
SHARDED = {**{f"example_scripts/fidelity/s{i}.py": f'print("{i}")\n' for i in range(5)},
           **{f"example_scripts/fidelity/s{i}.expected": f"{i}\n" for i in range(5)},
           **{f"tests/fidelity_reject/r{i}.py": '# stand-in: refuse\nprint("x")\n' for i in range(3)},
           **{f"tests/fidelity_reject/r{i}.error": f"{REFUSAL}\n" for i in range(3)},
           "example_scripts/fidelity/half_written.py": 'print("no expectation")\n'}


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
               "src/transpile/contract_passta.py": MARKERS.read_text(encoding="utf-8"),
               "src/refute/limits.py": LIMITS.read_text(encoding="utf-8"), **files}
    for name, text in planted.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
    (base / "stand_in.py").write_text(STAND_IN, encoding="utf-8")
    (base / "stand_in_palc.py").write_text(STAND_IN_PALC, encoding="utf-8")
    return root.resolve()


def harness_cmd(base: Path, root: Path, extra: tuple[str, ...] = (), timeout: int = 120) -> list[str]:
    stand_in = shlex.join([sys.executable, "-I", "-B", str(base / "stand_in.py")])
    stand_in_palc = shlex.join([sys.executable, "-I", "-B", str(base / "stand_in_palc.py")])
    palc = ["--palc", stand_in_palc] if "--warm" in extra else []
    return [sys.executable, "-S", "-B", str(root / "tests" / "test_fidelity.py"), "--jobs", "2", "--timeout",
            str(timeout), "--pastalean", stand_in, *palc, *extra]


def run_harness(files: dict[str, str], env: dict[str, str] | None = None, extra: tuple[str, ...] = (),
                timeout: int = 120, events: list[str] | None = None) -> tuple[int, list[str]]:
    """Run the harness copy to its end: its exit status and the lines of its standard output; with `events`, the
    lines the stand-ins wrote as they started go into it. The harness starts outside the scratch root, so a path it
    resolves against its working directory instead of its root goes wrong."""
    with tempfile.TemporaryDirectory(prefix="fidelity-self-check-") as tmp:
        root = make_root(Path(tmp), files)
        log = Path(tmp) / "events"
        r = subprocess.run(harness_cmd(Path(tmp), root, extra, timeout), cwd=tmp,
                           env={**(env or clean_env()), EVENTS: str(log), SIGNAL: str(Path(tmp) / "signal")},
                           stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=300)
        if events is not None and log.exists():
            events.extend(log.read_text(encoding="utf-8").splitlines())
    return r.returncode, r.stdout.splitlines()


def report(lines: list[str]) -> list[str]:
    """The lines that name a case or give the totals."""
    return [line for line in lines if line.startswith(("ok   ", "FAIL ", "XFAIL ", "RESULT:"))]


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


def test_warm_cases_run_in_the_evaluator():
    code, out = run_harness(WARM, extra=("--warm",))
    expect(out, ["FAIL example_scripts/fidelity/warm_adds",
                 "     pastalean's output differs from CPython's",
                 "     --- CPython",
                 "     +++ pastalean",
                 "     @@ -1 +1,2 @@",
                 "      one line",
                 "     +an extra line",
                 "ok   example_scripts/fidelity/warm_agrees",
                 "FAIL example_scripts/fidelity/warm_refused",
                 "     pastalean run exited with status 1",
                 "     pastalean printed nothing",
                 "     stderr (last 1 lines):",
                 f"     error: {REFUSAL}",
                 "ok   tests/fidelity_reject/refused",
                 "RESULT: 2 passed, 2 failed, 4 total"])
    check(code == 1, f"exit status {code}")


# What a translation gives `pastalean batch`: generated code keeps `main` in its namespace, with a runnable twin.
NAMESPACED_LEAN = ("import PastaLean\nnamespace PastaLean.User.Root\n\ndef main'rn : IO Unit := IO.println \"x\"\n\n"
                   "def main : IO Unit := main'rn\n\nend PastaLean.User.Root\n")
ROOT_MAIN = "def main : IO Unit := PastaLean.User.Root.main'rn"


def load_harness():
    """The harness under check, imported as a module (its `main` does not run)."""
    spec = importlib.util.spec_from_file_location("fidelity_harness_under_check", HARNESS)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def test_batch_writes_what_the_harness_reads():
    # The real `pastalean batch` of this repository, with the Lean translation replaced: its progress lines and its
    # summary must read as the harness reads them, and with --root-main the Lean must carry the root `main`.
    try:
        import pastalean
        from pastalean import main as cli
        from pastalean.api import TranslationResult
    except ImportError as e:
        raise AssertionError(f"cannot import pastalean ({e}); run the self-checks with `uv run`")
    where = Path(pastalean.__file__).resolve().parent
    check(where == ROOT / "src", f"pastalean is imported from {where}, not from {ROOT / 'src'}")
    harness = load_harness()

    class Session:
        def __enter__(self):
            return self

        def __exit__(self, *exc):
            return False

        def translate_files(self, paths):
            return [TranslationResult(ok=True, lean_code=NAMESPACED_LEAN, source_path=Path(p)) for p in paths]

    real_session = cli._session_from
    cli._session_from = lambda args, **overrides: Session()
    try:
        with tempfile.TemporaryDirectory(prefix="fidelity-self-check-batch-") as tmp:
            programs = [Path(tmp, f"program_{i}.py") for i in range(2)]
            for program in programs:
                program.write_text('print("x")\n', encoding="utf-8")
            for flags, root_main in ((["--root-main"], True), ([], False)):
                summary = Path(tmp, "summary.json")
                out, err = io.StringIO(), io.StringIO()
                with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                    code = cli.main(["batch", *map(str, programs), "--mode", "run", "--emit-lean", *flags,
                                     "--summary", str(summary)])
                check(code == 0, f"batch {flags} exited with status {code}: {err.getvalue()!r}")
                lines = out.getvalue().splitlines(keepends=True)
                finished = [harness.batch_line_path(line.encode()) for line in lines]
                check(finished == [p.resolve() for p in programs],
                      f"batch printed {lines!r}, which the harness reads as finishing {finished}")
                records = harness.read_summary(summary)
                check(records is not None and set(records) == {p.resolve() for p in programs},
                      f"the harness reads batch's summary as {records!r}")
                for rec in records.values():
                    after_namespace = rec["lean"].partition("end PastaLean.User.Root")[2].splitlines()
                    check((ROOT_MAIN in after_namespace) == root_main,
                          f"with flags {flags}, the Lean after its namespace reads {after_namespace!r}")
    finally:
        cli._session_from = real_session


def test_warm_evaluator_restarts_after_a_hang_or_an_exit():
    code, out = run_harness(STALLS, extra=("--warm", "--jobs", "1"), timeout=10)
    expect(report(out), ["FAIL example_scripts/fidelity/stall_1_hangs",
                         "ok   example_scripts/fidelity/stall_2_dies",
                         "ok   example_scripts/fidelity/stall_3_after",
                         "RESULT: 2 passed, 1 failed, 3 total"])
    check("     pastalean run timed out after 10s" in out, "the hang is not reported as a timeout")
    check(COLD_NOTE.format(3) in out, "the exit is not reported")
    at = out.index(COLD_NOTE.format(3))
    expect(out[at + 1:at + 3], ["     palc eval's stderr (last 1 lines):", "     the stand-in palc dies"])
    check(code == 1, f"exit status {code}")


def test_a_garbled_reply_fails_with_palcs_stderr():
    events: list[str] = []
    code, out = run_harness(GARBLED, extra=("--warm",), events=events)
    expect(out, ["FAIL example_scripts/fidelity/garbled",
                 "     pastalean run exited with status 1",
                 "     pastalean printed nothing",
                 "     stderr (last 2 lines):",
                 "     the stand-in palc garbles",
                 "     palc eval sent a reply that cannot be read (not a frame header), so it was stopped",
                 "ok   example_scripts/fidelity/garbled_next",
                 "RESULT: 1 passed, 1 failed, 2 total"])
    check(events.count("palc") == 2, f"palc started {events.count('palc')} times, expected twice")
    check(code == 1, f"exit status {code}")


def test_a_reply_cut_short_by_palcs_exit_is_checked_cold():
    # The same exit as `palc dies`, a moment later: it is checked cold, with palc's own status and stderr.
    code, out = run_harness(CUT_SHORT, extra=("--warm",))
    expect(out, ["ok   example_scripts/fidelity/cut_before_end",
                 COLD_NOTE.format(3),
                 "     palc eval's stderr (last 1 lines):",
                 "     the stand-in palc ends before its end line",
                 "ok   example_scripts/fidelity/cut_in_body",
                 COLD_NOTE.format(3),
                 "     palc eval's stderr (last 1 lines):",
                 "     the stand-in palc ends in its body",
                 "ok   example_scripts/fidelity/cut_in_header",
                 COLD_NOTE.format(3),
                 "     palc eval's stderr (last 1 lines):",
                 "     the stand-in palc ends in its header",
                 "RESULT: 3 passed, 0 failed, 3 total"])
    check(code == 0, f"exit status {code}")


def test_a_wrong_end_line_fails():
    events: list[str] = []
    code, out = run_harness(WRONG_END, extra=("--warm",), events=events)
    expect(out, ["FAIL example_scripts/fidelity/wrong_end",
                 "     pastalean run exited with status 1",
                 "     pastalean printed nothing",
                 "     stderr (last 1 lines):",
                 "     palc eval sent a reply that cannot be read (not the end line), so it was stopped",
                 "ok   example_scripts/fidelity/wrong_end_next",
                 "RESULT: 1 passed, 1 failed, 2 total"])
    check(events.count("palc") == 2, f"palc started {events.count('palc')} times, expected twice")
    check(code == 1, f"exit status {code}")


def test_a_program_that_ends_palc_is_checked_cold():
    code, out = run_harness(ENDS_PALC, extra=("--warm",))
    expect(out, ["FAIL example_scripts/fidelity/ends_with_a_refusal",
                 COLD_NOTE.format(1),
                 "     pastalean run exited with status 1",
                 "     pastalean printed nothing",
                 "     stderr (last 1 lines):",
                 f"     {ABORT}",
                 "ok   example_scripts/fidelity/ends_with_status_0",
                 COLD_NOTE.format(0),
                 "RESULT: 1 passed, 1 failed, 2 total"])
    check(code == 1, f"exit status {code}")


def test_cold_reruns_keep_to_jobs():
    # Two palc processes each end on their program at about the same time, and both programs run again cold, which
    # takes two seconds each; with --jobs 1 the second waits for the first.
    events: list[str] = []
    code, out = run_harness(TWO_ENDS, extra=("--warm", "--warm-jobs", "2", "--jobs", "1"), events=events)
    expect(report(out), ["ok   example_scripts/fidelity/ends_a",
                         "ok   example_scripts/fidelity/ends_b",
                         "RESULT: 2 passed, 0 failed, 2 total"])
    check(out.count(COLD_NOTE.format(0)) == 2, f"{out.count(COLD_NOTE.format(0))} cold-rerun notes, expected 2")
    runs = [event for event in events if event.startswith("run ")]
    expect(runs, ["run starts", "run ends", "run starts", "run ends"])
    check(code == 0, f"exit status {code}")


def test_cold_cases_run_beside_the_warm_ones():
    # The warm case waits for the cold one, so with one worker for both it would time out.
    code, out = run_harness(BESIDE, extra=("--warm", "--jobs", "1"), timeout=10)
    expect(report(out), ["ok   example_scripts/fidelity/waits_for_a_cold_case",
                         "ok   tests/fidelity_reject/signals",
                         "RESULT: 2 passed, 0 failed, 2 total"])
    check(code == 0, f"exit status {code}")


def palc_boot_fails_once(mode: str, extra: tuple[str, ...], first: str) -> None:
    """With the stand-in palc set to `mode`, the first warm case fails with `first`, the others at once with it, and
    palc is started once."""
    events: list[str] = []
    code, out = run_harness(WARM_THREE, env=clean_env(**{PALC_BOOT: mode}), extra=("--warm", *extra), events=events)
    expect(report(out), ["FAIL example_scripts/fidelity/w0",
                         "FAIL example_scripts/fidelity/w1",
                         "FAIL example_scripts/fidelity/w2",
                         "ok   tests/fidelity_reject/refused",
                         "RESULT: 1 passed, 3 failed, 4 total"])
    later = f"     not run: palc eval failed to boot earlier in this run ({first})"
    check(out.count(f"     {first}") == 1, f"{out.count(f'     {first}')} lines {first!r}, expected 1")
    check(out.count(later) == 2, f"{out.count(later)} lines {later!r}, expected 2")
    check(events.count("palc") == 1, f"palc started {events.count('palc')} times, expected once")
    check(code == 1, f"exit status {code}")


def test_a_failed_palc_boot_is_not_tried_again():
    palc_boot_fails_once("fails", (), "palc eval exited with status 4 while booting: the stand-in palc cannot boot")


def test_a_hanging_palc_boot_is_waited_for_once():
    palc_boot_fails_once("hangs", ("--boot-timeout", "2"), "palc eval did not boot within 2s")


def test_a_restart_that_fails_once_is_tried_again():
    # With a restart after every program: palc's second start fails, the third (the retry) boots.
    events: list[str] = []
    code, out = run_harness(WARM_THREE, env=clean_env(**{PALC_BOOT: "fails at start 2"}),
                            extra=("--warm", "--warm-restart", "1"), events=events)
    expect(report(out), ["ok   example_scripts/fidelity/w0",
                         "ok   example_scripts/fidelity/w1",
                         "ok   example_scripts/fidelity/w2",
                         "ok   tests/fidelity_reject/refused",
                         "RESULT: 4 passed, 0 failed, 4 total"])
    check(events.count("palc") == 4, f"palc started {events.count('palc')} times, expected 4")
    check(code == 0, f"exit status {code}")


def test_a_restart_that_fails_twice_is_not_tried_again():
    events: list[str] = []
    code, out = run_harness(WARM_THREE, env=clean_env(**{PALC_BOOT: "fails from start 2"}),
                            extra=("--warm", "--warm-restart", "1"), events=events)
    expect(report(out), ["ok   example_scripts/fidelity/w0",
                         "FAIL example_scripts/fidelity/w1",
                         "FAIL example_scripts/fidelity/w2",
                         "ok   tests/fidelity_reject/refused",
                         "RESULT: 2 passed, 2 failed, 4 total"])
    exited = "palc eval exited with status 4 while booting: the stand-in palc cannot boot"
    first = f"a restart failed twice in a row: first: {exited}; retry: {exited}"
    check(out.count(f"     {first}") == 1, f"{out.count(f'     {first}')} lines {first!r}, expected 1")
    later = f"     not run: palc eval failed to boot earlier in this run ({first})"[:150]  # a report line is cut at 200
    check(sum(line.startswith(later) for line in out) == 1, f"lines starting {later!r}: not 1")
    check(events.count("palc") == 3, f"palc started {events.count('palc')} times, expected 3")
    check(code == 1, f"exit status {code}")


def test_a_retried_boot_waits_its_turn_and_keeps_both_reasons():
    # Three workers boot in turn: the first boots (slowly, so the others are waiting), the second fails, and its retry
    # comes after the third worker's boot, so the third boots and the retry is the start that hangs. The second
    # worker had never booted, so its message says a boot, not a restart, failed, and it gives both reasons.
    events: list[str] = []
    code, out = run_harness(WARM_THREE, env=clean_env(**{PALC_BOOT: "starts slow fails ok hangs"}),
                            extra=("--warm", "--warm-jobs", "3", "--boot-timeout", "3"), events=events)
    lines = report(out)
    warm_ok = [line for line in lines if line.startswith("ok   example_scripts/fidelity/w")]
    warm_failed = [line for line in lines if line.startswith("FAIL example_scripts/fidelity/w")]
    check(len(warm_ok) == 2 and len(warm_failed) == 1, f"the warm cases read {lines!r}, expected 2 ok and 1 FAIL")
    expect(lines[-2:], ["ok   tests/fidelity_reject/refused", "RESULT: 3 passed, 1 failed, 4 total"])
    exited = "palc eval exited with status 4 while booting: the stand-in palc cannot boot"
    both = f"     a boot failed twice in a row: first: {exited}; retry: palc eval did not boot within 3s"
    check(out.count(both) == 1, f"{out.count(both)} lines {both!r}, expected 1")
    check(events.count("palc") == 4, f"palc started {events.count('palc')} times, expected 4")
    check(code == 1, f"exit status {code}")


def test_a_stalled_translation_costs_only_its_program():
    events: list[str] = []
    code, out = run_harness(CHUNK_STALLS, extra=("--warm", "--translate-chunk", "3"), timeout=8, events=events)
    expect(report(out), ["ok   example_scripts/fidelity/chunk_1",
                         "FAIL example_scripts/fidelity/chunk_2_hangs",
                         "ok   example_scripts/fidelity/chunk_3",
                         "ok   example_scripts/fidelity/chunk_4",
                         "RESULT: 3 passed, 1 failed, 4 total"])
    problem = "     pastalean batch timed out after 8s before it finished this program"
    check(problem in out, f"no line {problem!r}")
    check(events.count("batch") == 2, f"{events.count('batch')} batch runs, expected 2")
    check(code == 1, f"exit status {code}")


def test_a_batch_that_finishes_its_programs_ends_a_run_of_stalls():
    # The batch between the two crashes finished every program it was given, so the second crash is not the second
    # failure in a row (a fifth batch would take lost_5 alone). The two programs whose Lean went with that batch's
    # lost summary run cold.
    events: list[str] = []
    code, out = run_harness(SUMMARY_LOST, extra=("--warm", "--translate-chunk", "2"), timeout=8, events=events)
    expect(report(out), ["FAIL example_scripts/fidelity/lost_1_crashes",
                         "ok   example_scripts/fidelity/lost_2",
                         "ok   example_scripts/fidelity/lost_3_stalls",
                         "FAIL example_scripts/fidelity/lost_4_crashes",
                         "ok   example_scripts/fidelity/lost_5",
                         "ok   example_scripts/fidelity/lost_6",
                         "RESULT: 4 passed, 2 failed, 6 total"])
    crashed = "     pastalean batch exited with status 3 before it finished this program"
    lost = ("     note: not translated warm: its translation was lost, as pastalean batch timed out after 8s without "
            "writing its summary; this verdict is from a cold `pastalean run`")
    check(out.count(crashed) == 2, f"{out.count(crashed)} lines {crashed!r}, expected 2")
    check(out.count(lost) == 2, f"{out.count(lost)} lines {lost!r}, expected 2")
    check(not any("in a row" in line for line in out), "a program after the second crash was not translated warm")
    check(events.count("batch") == 4, f"{events.count('batch')} batch runs, expected 4")
    check(code == 1, f"exit status {code}")


def cold_after_three_exits(status: int) -> str:
    return ("     note: not translated warm: pastalean batch exited three times in a row before it finished any "
            f"program, the third time given one program alone (pastalean batch exited with status {status}); this "
            "verdict is from a cold `pastalean run`")


def test_a_batch_that_cannot_start_leaves_every_program_to_cold_runs():
    # Two exits, then one more on a program given alone: none of the three is blamed, and every program runs cold.
    events: list[str] = []
    code, out = run_harness(WARM_THREE, env=clean_env(**{BATCH: "fails"}), extra=("--warm",), events=events)
    expect(report(out), ["ok   example_scripts/fidelity/w0",
                         "ok   example_scripts/fidelity/w1",
                         "ok   example_scripts/fidelity/w2",
                         "ok   tests/fidelity_reject/refused",
                         "RESULT: 4 passed, 0 failed, 4 total"])
    blamed = "before it finished this program"
    check(not any(blamed in line for line in out), f"a program was blamed: a line holds {blamed!r}")
    notes = out.count(cold_after_three_exits(2))
    check(notes == 3, f"{notes} cold-run notes, expected 3")
    check(events.count("batch") == 3, f"{events.count('batch')} batch runs, expected 3")
    check(code == 0, f"exit status {code}")


def test_programs_left_to_cold_runs_run_at_jobs():
    # Batch cannot start, so all four programs run cold, two seconds each. They run on the --jobs 2 pool, two at a
    # time, not one at a time on the single warm worker.
    events: list[str] = []
    code, out = run_harness(SLOW_FOUR, env=clean_env(**{BATCH: "fails"}), extra=("--warm",), events=events)
    expect(report(out), [*(f"ok   example_scripts/fidelity/slow_{i}" for i in range(4)),
                         "RESULT: 4 passed, 0 failed, 4 total"])
    runs = [event for event in events if event.startswith("run ")]
    check(runs.count("run starts") == 4, f"{runs.count('run starts')} cold runs, expected 4")
    expect(runs[:2], ["run starts", "run starts"])
    check(code == 0, f"exit status {code}")


def test_two_neighbors_that_crash_batch_cost_only_themselves():
    # After the second crash the next program goes alone, batch finishes it, and the rest is translated warm.
    events: list[str] = []
    code, out = run_harness(FEATURE_CRASHES, extra=("--warm",), events=events)
    expect(report(out), ["FAIL example_scripts/fidelity/feature_1_crashes",
                         "FAIL example_scripts/fidelity/feature_2_crashes",
                         "ok   example_scripts/fidelity/feature_3",
                         "ok   example_scripts/fidelity/feature_4",
                         "RESULT: 2 passed, 2 failed, 4 total"])
    crashed = "     pastalean batch exited with status 3 before it finished this program"
    check(out.count(crashed) == 2, f"{out.count(crashed)} lines {crashed!r}, expected 2")
    check(not any("note:" in line or "not translated" in line for line in out),
          "a program after the two crashes was not translated warm")
    check(events.count("batch") == 4, f"{events.count('batch')} batch runs, expected 4")
    check(code == 1, f"exit status {code}")


def test_two_neighbors_that_hang_batch_cost_only_themselves():
    events: list[str] = []
    code, out = run_harness(FEATURE_HANGS, extra=("--warm",), timeout=8, events=events)
    expect(report(out), ["FAIL example_scripts/fidelity/feature_1_hangs",
                         "FAIL example_scripts/fidelity/feature_2_hangs",
                         "ok   example_scripts/fidelity/feature_3",
                         "ok   example_scripts/fidelity/feature_4",
                         "RESULT: 2 passed, 2 failed, 4 total"])
    hung = "     pastalean batch timed out after 8s before it finished this program"
    check(out.count(hung) == 2, f"{out.count(hung)} lines {hung!r}, expected 2")
    check(not any("note:" in line or "not translated" in line for line in out),
          "a program after the two hangs was not translated warm")
    check(events.count("batch") == 3, f"{events.count('batch')} batch runs, expected 3")
    check(code == 1, f"exit status {code}")


def test_planted_case_must_fail():
    for warm in ((), ("--warm",)):
        code, out = run_harness({**AGREES, **PLANTED}, extra=("--planted", *warm))
        expect(out, ["ok   example_scripts/fidelity/agrees",
                     "XFAIL tests/fidelity_planted/wrong (planted: failed as required)",
                     "     pastalean's output differs from wrong.expected",
                     "     --- wrong.expected",
                     "     +++ pastalean",
                     "     @@ -1 +1 @@",
                     "     -the planted expectation",
                     "     +the program prints this line",
                     "RESULT: 1 passed, 0 failed, 1 total; planted: 1 of 1 failed as planted"])
        check(code == 0, f"exit status {code} with {warm}")
        check(not any(line.startswith("FAIL") for line in out), f"a green run printed a FAIL line with {warm}")


def test_planted_case_that_passes_fails_the_run():
    code, out = run_harness({**AGREES, **PLANTED_RIGHT}, extra=("--planted",))
    expect(out, ["ok   example_scripts/fidelity/agrees",
                 "FAIL tests/fidelity_planted/right (planted: it did not fail for the planted difference)",
                 "     CPython prints right.expected exactly; a planted expectation must be wrong",
                 "RESULT: 1 passed, 0 failed, 1 total; planted: 0 of 1 failed as planted"])
    check(code == 1, f"exit status {code}")


def test_planted_needs_a_case():
    code, out = run_harness(AGREES, extra=("--planted",))
    expect(out, ["no planted case found in tests/fidelity_planted; --planted needs one to prove the checks can fail"])
    check(code == 1, f"exit status {code}")


def test_shards_split_the_cases():
    _, every = run_harness(SHARDED, extra=("--list",))
    _, first = run_harness(SHARDED, extra=("--list", "--shard", "1/2"))
    _, second = run_harness(SHARDED, extra=("--list", "--shard", "2/2"))
    half_written = "example_scripts/fidelity/half_written"
    check(half_written in first and half_written in second, "a half-written case is not in every shard")
    real = [name for name in every if name != half_written]
    one, two = [n for n in first if n != half_written], [n for n in second if n != half_written]
    check(sorted(one + two) == sorted(real), f"the shards {one} and {two} do not split {real}")
    # five programs and three refusals, each kind dealt in turn: 3 + 2 and 2 + 1
    check(len(one) == 5 and len(two) == 3, f"shard sizes {len(one)} and {len(two)}, expected 5 and 3")
    code, _ = run_harness(SHARDED, extra=("--list", "--shard", "3/2"))
    check(code == 2, f"--shard 3/2 exited with status {code}, expected a usage error")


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

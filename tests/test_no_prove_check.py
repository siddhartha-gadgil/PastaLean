"""Unit checks for the compile check `pastalean translate` runs when it leaves the proofs to the editor
(no --prove-asserts). That check is meant to skip every `taste?` proof search. An emitted proof can hold
`taste?` after other tactics (a contract spec runs `mvcgen` first), and a check that still runs the
search there takes as long as proving the file. The Lean run is replaced by a stand-in that records the
command and the file it was given, so no Lean backend is needed.

Run with `uv run python tests/test_no_prove_check.py`.
"""

from __future__ import annotations

import argparse
import contextlib
import io
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import pastalean.backend.lean as lean_module  # noqa: E402
import pastalean.main as main_module  # noqa: E402
from pastalean.api import TranslationResult  # noqa: E402

# The option `taste?` reads before it searches (declared in PastaLean/PyVerify/Refute/Tactic.lean).
SKIP_OPTION = "pastalean.taste.skip"

# A generated file's preamble and one definition for the proofs below to be about.
PREAMBLE = """\
import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Std.Do

set_option linter.all false

set_option maxHeartbeats 800000

namespace PastaLean.User.Root

def double (x : Nat) : Id Nat := do
  return x + x
"""

# Proof shapes the generator emits. `taste?` searches wherever it sits, so the check has to skip it in
# each of them, not only right after `by`.
TRY_MVCGEN_THEN_TASTE = """
theorem double_spec (x : Nat) : (double x).run = x + x := by
  try mvcgen [double, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start]
  try taste?
  all_goals sorry
"""

MVCGEN_THEN_TASTE = """
theorem double_spec (x : Nat) : (double x).run = x + x := by
  mvcgen [double, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start]
  taste?
  all_goals sorry
"""

MVCGEN_WITH_TASTE = """
theorem double_spec (x : Nat) : (double x).run = x + x := by
  mvcgen [double] with taste?
"""

ONE_LINE_TASTE = """
theorem double_twice : (double 2).run = 4 := by taste?
"""

WRAPPED_TASTE = """
theorem double_zero :
    (double 0).run = 0 := by
  taste?
"""


def check(cond, message):
    if not cond:
        raise AssertionError(message)


def program(*proofs: str) -> str:
    return PREAMBLE + "".join(proofs) + "\nend PastaLean.User.Root\n"


class RecordingSubprocess:
    """Stands in for `subprocess` inside `pastalean.backend.lean`. Records each command with the text
    of the file it names (the check deletes its temporary copy afterwards) and reports success."""

    TimeoutExpired = subprocess.TimeoutExpired

    def __init__(self):
        self.calls: list[tuple[list[str], str]] = []

    def run(self, argv, **_kwargs):
        argv = [str(a) for a in argv]
        self.calls.append((argv, Path(argv[-1]).read_text(encoding="utf-8")))
        return subprocess.CompletedProcess(argv, 0, stdout="", stderr="")


class FixedSession:
    """Stands in for `Session`: every translation returns the given Lean."""

    def __init__(self, lean_code: str):
        self.lean_code = lean_code

    def __enter__(self):
        return self

    def __exit__(self, *_exc):
        return False

    def translate_file(self, _source):
        return TranslationResult(ok=True, lean_code=self.lean_code)


def checked(lean_code: str, prove_asserts: bool = False):
    """Run `pastalean translate --check` on a translation that yields `lean_code`. Return the exit code
    and the one recorded Lean run as (command, file text)."""
    recorder = RecordingSubprocess()
    saved = (lean_module.subprocess, lean_module.lake_executable, main_module._session_from)
    lean_module.subprocess = recorder
    lean_module.lake_executable = lambda: "lake"
    main_module._session_from = lambda _args, **_kw: FixedSession(lean_code)
    args = argparse.Namespace(file="program.py", output=os.devnull, check=True,
                              prove_asserts=prove_asserts, timeout=60.0)
    try:
        with contextlib.redirect_stderr(io.StringIO()):
            code = main_module.cmd_translate(args)
    finally:
        lean_module.subprocess, lean_module.lake_executable, main_module._session_from = saved
    check(len(recorder.calls) == 1, f"expected one Lean run, got {len(recorder.calls)}")
    return code, recorder.calls[0]


def skip_settings(argv: list[str], text: str) -> list[str]:
    """Names of the options this run sets to true before the file's first `taste?`: by a `-D` flag on
    the command (a `weak.` prefix dropped), or by a `set_option` command in the file."""
    names = []
    for arg in argv:
        match = re.fullmatch(r"-D(?:weak\.)?([\w.]+)=true", arg)
        if match:
            names.append(match.group(1))
    first = text.find("taste?")
    head = text if first < 0 else text[:first]
    names += re.findall(r"^set_option ([\w.]+) true[ \t]*$", head, re.M)
    return names


def skips_every_taste(argv: list[str], text: str) -> bool:
    """True when this Lean run cannot start a `taste?` proof search: no `taste?` is left in the file, or
    the option `taste?` reads before searching is set for the whole file."""
    return "taste?" not in text or SKIP_OPTION in skip_settings(argv, text)


def assert_skipped(proof: str, name: str) -> None:
    code, (argv, text) = checked(program(proof))
    check(code == 0, f"{name}: the check reported a failure (exit {code})")
    left = [line.strip() for line in text.splitlines() if "taste?" in line]
    check(skips_every_taste(argv, text),
          f"{name}: the check elaborates {left} with nothing set to skip it, so it runs the proof "
          f"search (command {argv[:-1]})")


def test_oracle_controls():
    plain = ["lake", "env", "lean", "f.lean"]
    block = "theorem t : True := by\n  try mvcgen [f]\n  try taste?\n  all_goals sorry\n"

    def flagged(flag):
        return plain[:3] + [flag] + plain[3:]

    check(not skips_every_taste(plain, block), "control: a plain run of a `try taste?` block searches")
    check(skips_every_taste(flagged("-Dweak.pastalean.taste.skip=true"), block), "control: weak -D flag")
    check(skips_every_taste(flagged("-Dpastalean.taste.skip=true"), block), "control: -D flag")
    check(skips_every_taste(plain, "set_option pastalean.taste.skip true\n" + block),
          "control: set_option before the first taste?")
    check(skips_every_taste(plain, block.replace("try taste?", "try sorry")), "control: no taste? left")
    check(not skips_every_taste(flagged("-Dpastalean.taste.refute=true"), block),
          "control: another option does not skip the search")
    check(not skips_every_taste(plain, block + "set_option pastalean.taste.skip true\n"),
          "control: an option set after the first taste? does not cover it")


def test_try_mvcgen_then_taste_is_skipped():
    assert_skipped(TRY_MVCGEN_THEN_TASTE, "try mvcgen, then try taste?")


def test_mvcgen_then_taste_is_skipped():
    assert_skipped(MVCGEN_THEN_TASTE, "mvcgen, then taste?")


def test_mvcgen_with_taste_is_skipped():
    assert_skipped(MVCGEN_WITH_TASTE, "mvcgen ... with taste?")


def test_one_line_taste_is_skipped():
    assert_skipped(ONE_LINE_TASTE, "by taste? on one line")


def test_wrapped_taste_is_skipped():
    assert_skipped(WRAPPED_TASTE, "by, then taste? on the next line")


def test_check_keeps_line_numbers():
    """The check reports diagnostics by line, and the user reads them against the emitted file, so
    every line without a `taste?` sits at the same line number in the checked file."""
    emitted = program(TRY_MVCGEN_THEN_TASTE, ONE_LINE_TASTE, WRAPPED_TASTE)
    _code, (_argv, text) = checked(emitted)
    want, got = emitted.splitlines(), text.splitlines()
    check(len(got) == len(want), f"checked file has {len(got)} lines, the emitted one {len(want)}")
    for number, line in enumerate(want, start=1):
        if "taste?" not in line:
            check(got[number - 1] == line, f"line {number} moved: {got[number - 1]!r} != {line!r}")


def test_prove_asserts_checks_the_proofs():
    """With --prove-asserts the proofs are concrete tactics, and the check must run them as emitted."""
    emitted = program(TRY_MVCGEN_THEN_TASTE)
    _code, (argv, text) = checked(emitted, prove_asserts=True)
    check(SKIP_OPTION not in skip_settings(argv, text), f"--prove-asserts check skips taste?: {argv}")
    check(text == emitted, "--prove-asserts check did not elaborate the emitted file as is")


def test_skip_settings_name_a_declared_option():
    """Lean drops a `-Dweak.` flag that names no declared option without a word, so a renamed option
    would bring the search back. Every skip setting the check uses has to name the option PastaLean
    declares, and `taste?` has to read it."""
    _code, (argv, text) = checked(program(TRY_MVCGEN_THEN_TASTE))
    declared = (ROOT / "PastaLean" / "PyVerify" / "Refute" / "Tactic.lean").read_text(encoding="utf-8")
    tactic = (ROOT / "PastaLean" / "PyVerify" / "AssertTactic.lean").read_text(encoding="utf-8")
    for name in skip_settings(argv, text):
        check(re.search(rf"^register_option {re.escape(name)} : Bool", declared, re.M),
              f"the check sets {name}, which Refute/Tactic.lean does not declare")
    check(re.search(rf"^register_option {re.escape(SKIP_OPTION)} : Bool", declared, re.M),
          f"Refute/Tactic.lean no longer declares {SKIP_OPTION}")
    check(f"{SKIP_OPTION}.get" in tactic, f"taste? (AssertTactic.lean) no longer reads {SKIP_OPTION}")


def main() -> int:
    failures = 0
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                fn()
                print(f"ok   {name}")
            except AssertionError as e:
                failures += 1
                print(f"FAIL {name}: {e}")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())

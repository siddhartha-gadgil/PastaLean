"""Unit checks for `pastalean.backend.lean.parse_diagnostics`. The samples are verbatim
`lake env lean` output. No Lean backend needed.

Run with `uv run python tests/test_lean_diagnostics.py`.
"""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from pastalean.backend.lean import parse_diagnostics  # noqa: E402

TYPE_MISMATCH = """\
/tmp/bad.lean:2:8: error: Application type mismatch: The argument
  "hi"
has type
  String
but is expected to have type
  Nat
in the application
  f "hi"
/tmp/bad.lean:3:17: error: Type mismatch
  PUnit.unit
has type
  PUnit
but is expected to have type
  Nat
"""

SYNTH_FAILURE = """\
/tmp/bad2.lean:3:7: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Inhabited Foo

Hint: Adding the command `deriving instance Inhabited for Foo` may allow Lean to derive the missing instance.
"""


def check(cond, message):
    if not cond:
        raise AssertionError(message)


def test_continuation_lines_survive():
    diags = parse_diagnostics(TYPE_MISMATCH)
    check(len(diags) == 2, f"expected two diagnostics, got {len(diags)}")
    first, second = diags
    check((first.line, first.column) == (2, 8), f"wrong position: {first.line}:{first.column}")
    for fragment in ('"hi"', "has type", "String", "but is expected to have type", "Nat", 'f "hi"'):
        check(fragment in first.message, f"dropped {fragment!r} from: {first.message!r}")
    check("PUnit.unit" in second.message, f"second message truncated: {second.message!r}")
    check("PUnit" not in first.message, "second diagnostic's body leaked into the first")


def test_instance_failure_keeps_class_name():
    diags = parse_diagnostics(SYNTH_FAILURE)
    check(len(diags) == 1, f"expected one diagnostic, got {len(diags)}")
    message = diags[0].message
    check("Inhabited Foo" in message, f"class name dropped: {message!r}")
    check("deriving instance" in message, f"hint dropped: {message!r}")
    check(not message.endswith("\n"), "trailing blank lines should be trimmed")


def test_preamble_before_first_diagnostic_is_ignored():
    diags = parse_diagnostics("info: building Lean\n" + TYPE_MISMATCH)
    check(len(diags) == 2, f"expected two diagnostics, got {len(diags)}")
    check("building Lean" not in diags[0].message, "preamble leaked into a diagnostic")


def test_single_line_diagnostic_unchanged():
    diags = parse_diagnostics("/tmp/a.lean:12:4: error: unknown identifier 'foo'")
    check(len(diags) == 1, f"expected one diagnostic, got {len(diags)}")
    check(diags[0].message == "unknown identifier 'foo'", repr(diags[0].message))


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

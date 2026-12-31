"""The exact-mode real map is declared twice and the two halves must agree.

`Libraries/<lib>/Mapping.lean :: python<Lib>MemberMapReal?` says WHICH Lean function a member
lowers to in exact mode (`math.log` -> `pyMathLogR`, an `ℝ`). `src/transpile/driver.py ::
REAL_TRANSCENDENTAL_MEMBERS` says which Python expressions are therefore `ℝ`-valued, which is what
`annotate_real_flow` needs to type the variables that receive them. A member in the Lean map but
not the Python set produces an `ℝ` into a slot typed `ℚ`; the reverse widens a function to `ℝ` for
nothing. Nothing else ties them together.

Run with `uv run python tests/test_real_map_sync.py`.
"""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

from pastalean.transpile.driver import REAL_TRANSCENDENTAL_MEMBERS  # noqa: E402

MAPPINGS = {lib: ROOT / "Libraries" / lib / "Mapping.lean" for lib in REAL_TRANSCENDENTAL_MEMBERS}
ARM = re.compile(r'\|\s*"([^"]+)"\s*=>\s*some')


def lean_real_members(path: Path) -> set[str]:
    """The members matched by that file's `...MemberMapReal?`, read off its match arms."""
    text = path.read_text()
    rest = text[text.index("MemberMapReal?"):]
    # The map ends where the next declaration (or its docstring) begins.
    body = re.split(r"\n\n(?=/--|def |@\[|end )", rest)[0]
    return {m.group(1) for m in ARM.finditer(body)}


def main() -> int:
    failures = 0
    for lib, expected in sorted(REAL_TRANSCENDENTAL_MEMBERS.items()):
        got = lean_real_members(MAPPINGS[lib])
        if got != set(expected):
            failures += 1
            print(f"FAIL {lib}: only in Lean {sorted(got - set(expected))}, "
                  f"only in driver.py {sorted(set(expected) - got)}")
        else:
            print(f"ok   {lib} ({len(got)} members)")
    return failures


if __name__ == "__main__":
    raise SystemExit(main())

"""Check that `PastaLean/PyAPI/Unicode/Tables.lean` still holds the tables its interpreter produces.

The table is generated data, and it is the normative character data compiled into PastaLean: a
program's translated output is decided by the table, not by whoever's interpreter happens to run
the transpiler. So a contributor on a different CPython does not change what PastaLean prints, and
`requires-python` does not have to be pinned on the table's account.

What has to hold is that the committed tables are what a CPython of the same Unicode version
produces, because the differential tests use such an interpreter as their oracle. That is the
comparison `src/gen_unicode_tables.py --check` makes: it ignores the interpreter version recorded
in the header, which moves with every CPython patch release while the character data does not.

Run with `uv run python tests/test_unicode_tables.py`.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GENERATOR = ROOT / "src" / "gen_unicode_tables.py"


def main() -> int:
    result = subprocess.run(
        [sys.executable, str(GENERATOR), "--check"], capture_output=True, text=True, cwd=ROOT
    )
    # The generator reports its entry counts on stderr; only its last line is the verdict.
    verdict = result.stderr.strip().splitlines()[-1] if result.stderr.strip() else ""
    if result.returncode == 0:
        print(f"ok   {verdict}")
        return 0
    if result.returncode == 2:
        # A different Unicode version cannot check these tables, and is not a failure.
        print(f"skip {verdict}")
        return 0
    print(f"FAIL {verdict}")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())

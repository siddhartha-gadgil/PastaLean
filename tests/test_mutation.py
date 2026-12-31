"""Differential checks for in-place mutation: each program in `example_scripts/mutation/` must
print the same under CPython and as translated Lean (`pastalean run`).

PALC only compile-checks, and every mutation bug in this directory COMPILED CLEAN while printing a
different answer — so a translate-and-elaborate gate would never have caught one of them.

Run with `uv run python tests/test_mutation.py`.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "example_scripts" / "mutation"


def main() -> int:
    failures = 0
    for prog in sorted(EXAMPLES.glob("*.py")):
        ref = subprocess.run([sys.executable, str(prog)], capture_output=True, text=True)
        if ref.returncode != 0:
            # An optional third-party dependency (numpy) is absent, so there is nothing to compare
            # against; PALC still compile-checks the program. Any OTHER CPython failure is a broken
            # example and must not be read as an empty expected output.
            if "ModuleNotFoundError" in ref.stderr:
                print(f"skip {prog.name} (CPython: {ref.stderr.strip().splitlines()[-1]})")
                continue
            failures += 1
            print(f"FAIL {prog.name}: CPython exited {ref.returncode}\n{ref.stderr}")
            continue
        expected = ref.stdout
        got = subprocess.run(["uv", "run", "pastalean", "run", str(prog)], capture_output=True,
                             text=True, stdin=subprocess.DEVNULL, cwd=ROOT).stdout
        if got != expected:
            failures += 1
            print(f"FAIL {prog.name}\n--- CPython\n{expected}--- Lean\n{got}")
        else:
            print(f"ok   {prog.name}")
    return failures


if __name__ == "__main__":
    raise SystemExit(main())

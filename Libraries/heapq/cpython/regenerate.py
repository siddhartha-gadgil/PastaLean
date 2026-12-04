#!/usr/bin/env python3
"""Regenerate `Libraries/heapq/Converted.lean` from `heapq_core.py`.

    uv run python Libraries/heapq/cpython/regenerate.py

The Lean body is whatever `pastalean translate` emits — this script only rewrites the preamble,
which the translator writes for a standalone program: it drops `import Libraries` (a module inside
`Libraries` cannot import it) and renames the namespace from `PastaLean.User.Root` to
`Libraries.heapq.Converted`. No declaration is touched.
"""

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent.parent
SOURCE = HERE / "heapq_core.py"
TARGET = REPO / "Libraries" / "heapq" / "Converted.lean"
NAMESPACE = "Libraries.heapq.Converted"

BANNER = f"""/-
GENERATED — do not edit. Regenerate with:

    uv run python Libraries/heapq/cpython/regenerate.py

Source: `Libraries/heapq/cpython/heapq_core.py`, the heap algorithm of CPython's `Lib/heapq.py`
copied verbatim — https://github.com/python/cpython/blob/v3.12.3/Lib/heapq.py
-/
"""

def main() -> int:
    out = subprocess.run(
        [sys.executable, "-m", "pastalean", "translate", str(SOURCE), "--no-check", "--mode", "prove"],
        cwd=REPO, capture_output=True, text=True,
    )
    if out.returncode != 0:
        sys.stderr.write(out.stderr)
        return out.returncode
    lean = out.stdout
    if "pyUnsupported" in lean:
        sys.stderr.write("refusing to write: the translation degraded to pyUnsupported\n")
        return 1
    # The translator writes a standalone program's preamble. A module inside `Libraries` cannot
    # import `Libraries`, and cannot import the `PastaLean` root either (that root imports
    # `Libraries`, so it would be a cycle). `PastaLean.PyAPI` is the runtime alone — every name the
    # generated code uses — with no dependency back on this library.
    lean = lean.replace("import Libraries\n", "").replace("open Libraries\n", "")
    lean = lean.replace("import PastaLean\n", "import PastaLean.PyAPI\n")
    lean = lean.replace("namespace PastaLean.User.Root", f"namespace {NAMESPACE}")
    lean = lean.replace("end PastaLean.User.Root", f"end {NAMESPACE}")
    if "import PastaLean.PyAPI" not in lean or f"namespace {NAMESPACE}" not in lean:
        sys.stderr.write("refusing to write: namespace rewrite did not apply\n")
        return 1
    TARGET.write_text(BANNER + "\n" + lean)
    print(f"wrote {TARGET.relative_to(REPO)} ({len(lean.splitlines())} lines)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

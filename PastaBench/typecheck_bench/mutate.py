#!/usr/bin/env python3
"""Seed type errors into a corpus of ANNOTATED Python, one mutant per seeded error.

A hand-written negative corpus measures a checker against the errors its author thought of. A
mutation corpus does not: every annotated parameter/return in the corpus is a candidate, the flip is
mechanical (`int` -> `str`, and back), and the same mutants are handed to every tool.

Each mutant is written next to a copy of its unmutated ORIGINAL under the same name, so a scoring
harness can credit only diagnostics the seeding introduced, never pre-existing noise.

Files are copied out of their directories, so only sources whose imports all resolve in isolation are
used: the standard library, plus PastaLean's `contracts` DSL, for which a typed stub is written beside
the copies. A sibling or third-party import would otherwise surface as an error in every other tool.
Files that opt out of type checking with a leading `# type: ignore` (PEP 484) are skipped too: they are
deliberately ill-typed, so they are not a known-good corpus.

    uv run PastaBench/typecheck_bench/mutate.py example_scripts -o /tmp/tcbench --per-file 3
"""
from __future__ import annotations

import argparse
import ast
import json
import re
import shutil
import sys
from pathlib import Path

CONTRACTS_STUB = Path(__file__).resolve().parent / "contracts.pyi"
# `pastalean.contracts` is the canonical spelling; the bare name still resolves, and corpus files
# predating the rename use it.
STUB_ROOTS = ("pastalean", "contracts")

# The flip for each annotation we mutate. Chosen so the mutant is genuinely ill-typed wherever the
# slot is used at all: no Python type is both a `str` and an `int`, and neither supports the other's
# methods.
FLIP = {
    "int": "str", "float": "str", "bool": "str", "complex": "str",
    "str": "int",
    "list[int]": "str", "list[str]": "int", "List[int]": "str", "List[str]": "int",
    "list[float]": "str", "list[list[int]]": "str", "List[List[int]]": "str",
    "dict": "int", "set[int]": "str", "Set[int]": "str",
}


def _uses(name: str, fn: ast.AST) -> int:
    """How many times a parameter is READ in the body. A slot nothing reads cannot contradict its
    annotation, so mutating it would seed a non-error."""
    return sum(1 for n in ast.walk(fn)
               if isinstance(n, ast.Name) and n.id == name and isinstance(n.ctx, ast.Load))


def candidates(tree: ast.AST) -> list[tuple[ast.expr, str, str]]:
    """Every annotation worth flipping: `(node, original, replacement)`."""
    out = []
    for fn in ast.walk(tree):
        if not isinstance(fn, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        for a in fn.args.args + fn.args.posonlyargs + fn.args.kwonlyargs:
            if a.annotation is None or a.arg in ("self", "cls"):
                continue
            src = ast.unparse(a.annotation)
            if src in FLIP and _uses(a.arg, fn) > 0:
                out.append((a.annotation, src, FLIP[src]))
        if fn.returns is not None:
            src = ast.unparse(fn.returns)
            # A return annotation is only contradicted if the body actually returns a value.
            if src in FLIP and any(isinstance(n, ast.Return) and n.value is not None
                                   for n in ast.walk(fn)):
                out.append((fn.returns, src, FLIP[src]))
    return out


def _install_stub(d: Path) -> None:
    """Puts the contracts stub where a checker will find it, under both spellings."""
    shutil.copy(CONTRACTS_STUB, d / "contracts.pyi")
    pkg = d / "pastalean"
    pkg.mkdir(exist_ok=True)
    (pkg / "__init__.pyi").write_text("")
    shutil.copy(CONTRACTS_STUB, pkg / "contracts.pyi")


def self_contained(tree: ast.AST) -> bool:
    """Every import is stdlib or the stubbed contracts module (no relative imports)."""
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            roots = [a.name.split(".")[0] for a in n.names]
        elif isinstance(n, ast.ImportFrom):
            if n.level:
                return False
            roots = [(n.module or "").split(".")[0]]
        else:
            continue
        if any(r not in STUB_ROOTS and r not in sys.stdlib_module_names for r in roots):
            return False
    return True


def unchecked(source: str) -> bool:
    """A PEP 484 file-level `# type: ignore` in the comment block before the first statement."""
    for line in source.splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            return False
        if re.fullmatch(r"#\s*type:\s*ignore\s*", line):
            return True
    return False


def _replace(source: str, node: ast.expr, new: str) -> str:
    lines = source.splitlines(keepends=True)
    starts = [0]
    for ln in lines:
        starts.append(starts[-1] + len(ln))
    a = starts[node.lineno - 1] + node.col_offset
    b = starts[node.end_lineno - 1] + node.end_col_offset
    return source[:a] + new + source[b:]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("corpus", type=Path)
    ap.add_argument("-o", "--out", type=Path, required=True)
    ap.add_argument("--per-file", type=int, default=3, help="at most this many mutants per source file")
    args = ap.parse_args()

    orig_dir, mut_dir = args.out / "orig", args.out / "mut"
    for d in (orig_dir, mut_dir):
        d.mkdir(parents=True, exist_ok=True)
        for old in d.glob("*.py*"):
            old.unlink()
        shutil.rmtree(d / "pastalean", ignore_errors=True)
        _install_stub(d)

    manifest = []
    files = sorted(args.corpus.rglob("*.py")) if args.corpus.is_dir() else [args.corpus]
    for py in files:
        source = py.read_text(encoding="utf-8")
        try:
            tree = ast.parse(source)
        except SyntaxError:
            continue
        if unchecked(source) or not self_contained(tree):
            continue
        for i, (node, old, new) in enumerate(candidates(tree)[: args.per_file]):
            ident = f"{py.stem}__{i}"
            (orig_dir / f"{ident}.py").write_text(source, encoding="utf-8")
            (mut_dir / f"{ident}.py").write_text(_replace(source, node, new), encoding="utf-8")
            manifest.append({"id": ident, "source": str(py), "line": node.lineno,
                             "from": old, "to": new})

    (args.out / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    print(f"{len(manifest)} mutants from {len(files)} files -> {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

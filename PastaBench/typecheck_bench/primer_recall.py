#!/usr/bin/env python3
"""Differential type-checking RECALL on the `mypy_primer` corpus.

`bench_checkers.py` measures recall on `example_scripts`, the corpus PastaLean's own filters were
written against, which gives PastaLean home advantage on any column the differential rule does not
protect. This runs the same measurement on code nobody here wrote: the ~160 open-source projects
`mypy_primer` pins, every one of which already type-checks in its own CI.

Two trees are compared, project by project:

  * `orig/` — the corpus as cloned.
  * `mut/`  — the same tree with ONE annotation flipped per eligible file (`mutate.py`'s FLIP table).

A tool is credited with a CATCH when the mutated file gains a diagnostic — keyed by `(line, rule)` —
that the same file does not have in `orig/`. Credit is restricted to the mutated file itself: a flip
can perturb a module that imports it, but with many flips live at once that diagnostic cannot be
attributed to one mutant, so own-file evidence only. The rule is conservative and identical for
every tool.

Unlike `mutate.py` this keeps the tree shape, because a primer file's imports only resolve in place,
and it identifies a mutant by its path relative to the project rather than by basename: `utils.py`
occurs in dozens of these projects.

    uv run PastaBench/typecheck_bench/primer.py fetch /tmp/primer
    uv run PastaBench/typecheck_bench/primer_recall.py /tmp/primer -o /tmp/primer-recall
"""
from __future__ import annotations

import argparse
import ast
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src"))

from mutate import FLIP, candidates, _replace, unchecked  # noqa: E402

VENV_BIN = Path(__file__).resolve().parents[2] / ".venv" / "bin"
#: Per project, per tool. A handful of the big repos are genuinely slow under mypy and pyright; a
#: project that blows this is dropped from BOTH trees for that tool, so the tool's denominator
#: shrinks rather than its recall being scored against files it never read.
PROJECT_TIMEOUT = 900


# ---------------------------------------------------------------------------- what to check

def project_paths(projects_py: Path) -> dict[str, list[str]]:
    """Each project's own `paths` from `mypy_primer`'s `projects.py`, keyed by repo name.

    Checking a repo ROOT is not what these projects do in their own CI, and it does not merely add
    noise: `mypy .` over `PyGithub` aborts outright with `Duplicate module named "openapi"` and
    checks nothing, which would score as near-zero recall for a checker that never ran. `mypy_primer`
    pins the paths each project checks, so those are what every tool is pointed at here."""
    out: dict[str, list[str]] = {}
    tree = ast.parse(projects_py.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        kw = {k.arg: k.value for k in node.keywords if k.arg}
        loc = kw.get("location")
        if not isinstance(loc, ast.Constant) or not isinstance(loc.value, str):
            continue
        name = loc.value.rstrip("/").rsplit("/", 1)[-1]
        paths = kw.get("paths")
        if isinstance(paths, ast.List):
            vals = [e.value for e in paths.elts
                    if isinstance(e, ast.Constant) and isinstance(e.value, str)]
            if vals:
                out[name] = vals
    return out


#: A tool that aborts before checking anything must not be scored as having found nothing. These
#: are checker-level failures, not diagnostics: `mypy .` over `PyGithub` aborts with a duplicate
#: module, and a project whose own config turns on parallel mode aborts under a disabled cache. Left
#: undetected each one scores as perfect silence, which the differential rule then reads as zero
#: recall over every mutant in the project -- `core` alone is 5,869 of them.
FATAL = ("Duplicate module named", "Cannot find implementation",
         "is not a valid Python package name", "Cache must be enabled")

#: A top-level `error:` carries no file position, so it is the checker failing rather than reporting.
_TOPLEVEL_ERROR = re.compile(r"^error: ", re.MULTILINE)


def _aborted(out: str) -> bool:
    return any(f in out for f in FATAL) or bool(_TOPLEVEL_ERROR.search(out))


# ---------------------------------------------------------------------------- mutation

def mutate_tree(src: Path, dst: Path, project: str, paths: list[str]) -> list[dict]:
    """Copy `src` to `dst`, flipping one annotation per eligible file. Returns the manifest.

    The WHOLE tree is copied, because a primer file's imports only resolve in place, but only files
    under `paths` are mutated — those are the files the tools are pointed at.

    A mutant's `id` is its path relative to the PROJECT ROOT, which is also how every tool's
    diagnostics are keyed here: `utils.py` occurs in dozens of these projects."""
    if dst.exists():
        shutil.rmtree(dst)
    shutil.copytree(src, dst, symlinks=True, ignore=shutil.ignore_patterns(".git"))

    targets: list[Path] = []
    for rel in paths:
        root = dst / rel
        targets += sorted(root.rglob("*.py")) if root.is_dir() else ([root] if root.is_file() else [])

    manifest = []
    for py in targets:
        try:
            source = py.read_text(encoding="utf-8")
            tree = ast.parse(source)
        except (OSError, SyntaxError, UnicodeDecodeError):
            continue
        if unchecked(source):
            continue
        cand = candidates(tree)
        if not cand:
            continue
        node, old, new = cand[0]
        try:
            py.write_text(_replace(source, node, new), encoding="utf-8")
        except OSError:
            continue
        manifest.append({"id": str(py.relative_to(dst)), "project": project,
                         "line": node.lineno, "from": old, "to": new})
    return manifest


# ---------------------------------------------------------------------------- tools

Diags = dict[str, set[tuple[int, str]]]

LINE_RES = (
    re.compile(r"^(?P<f>[^\s:][^:]*\.py):(?P<l>\d+)(?::\d+)?: error: .*?(?:\[(?P<r>[\w-]+)\])?$"),
    re.compile(r"^(?P<f>[^\s:][^:]*\.py):(?P<l>\d+):\d+: error\[(?P<r>[\w-]+)\]"),
    re.compile(r"^ERROR (?P<f>[^\s:][^:]*\.py):(?P<l>\d+):\d+(?:-\d+(?::\d+)?)?: .*?(?:\[(?P<r>[\w-]+)\])?$"),
)


def _exe(name: str) -> str | None:
    cand = VENV_BIN / name
    if cand.exists():
        return str(cand)
    from shutil import which
    return which(name)


def _run(cmd: list[str], cwd: Path) -> str | None:
    """Tool output, or None if it could not be run to completion inside the deadline."""
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True,
                           timeout=PROJECT_TIMEOUT, errors="replace")
    except (subprocess.TimeoutExpired, OSError):
        return None
    return p.stdout + "\n" + p.stderr


def _from_lines(out: str | None, root: Path) -> Diags | None:
    """Diagnostics keyed by path RELATIVE TO THE PROJECT ROOT, not by basename."""
    if out is None or _aborted(out):
        return None
    hits: Diags = {}
    for line in out.splitlines():
        for rx in LINE_RES:
            m = rx.match(line.strip())
            if m:
                hits.setdefault(_rel(m["f"], root), set()).add((int(m["l"]), m["r"] or ""))
                break
    return hits


def _rel(f: str, root: Path) -> str:
    p = Path(f)
    try:
        return str((p if p.is_absolute() else root / p).resolve().relative_to(root.resolve()))
    except ValueError:
        return str(p)


def run_mypy(exe: str, d: Path, paths: list[str]) -> Diags | None:
    """`--cache-dir /dev/null` is not safe here: a project whose own config enables parallel mode
    makes mypy refuse to start without a cache. Give it a scratch cache instead, outside the repo."""
    with tempfile.TemporaryDirectory(prefix="mypy-cache-") as cache:
        return _from_lines(_run([exe, "--no-error-summary", "--ignore-missing-imports",
                                 "--cache-dir", cache, *paths], d), d)


def run_zuban(exe: str, d: Path, paths: list[str]) -> Diags | None:
    return _from_lines(_run([exe, "check", "--no-error-summary", "--ignore-missing-imports",
                             *paths], d), d)


def run_ty(exe: str, d: Path, paths: list[str]) -> Diags | None:
    return _from_lines(_run([exe, "check", "--output-format", "concise", *paths], d), d)


def run_pyrefly(exe: str, d: Path, paths: list[str]) -> Diags | None:
    inc = ", ".join(f'"{p}/**/*.py"' for p in paths)
    (d / "pyrefly.toml").write_text(f"project-includes = [{inc}]\n", encoding="utf-8")
    return _from_lines(_run([exe, "check", "--output-format=min-text"], d), d)


def run_pyright(exe: str, d: Path, paths: list[str]) -> Diags | None:
    out = _run([exe, "--outputjson", *paths], d)
    if out is None or _aborted(out):
        return None
    try:
        doc = json.loads(out[out.index("{"):out.rindex("}") + 1])
    except ValueError:
        return None
    hits: Diags = {}
    for g in doc.get("generalDiagnostics", []):
        if g.get("severity") == "error":
            hits.setdefault(_rel(g["file"], d), set()).add(
                (g["range"]["start"]["line"] + 1, g.get("rule", "")))
    return hits


def run_pastalean(_exe: str, d: Path, paths: list[str]) -> Diags | None:
    """PastaLean checks per FILE, so this drives it through the same chunked child-process sweep
    `primer.py precision` uses rather than one giant in-process call."""
    from primer import _chunk_diags, CHUNK, CHUNK_BYTES  # noqa: PLC0415

    files = sorted(str(f) for rel in paths for f in ((d / rel).rglob("*.py")
                   if (d / rel).is_dir() else ([d / rel] if (d / rel).is_file() else [])))
    work, cur, cur_bytes = [], [], 0
    for f in files:
        size = os.path.getsize(f)
        if cur and (len(cur) >= CHUNK or cur_bytes + size > CHUNK_BYTES):
            work.append((d.name, cur)); cur, cur_bytes = [], 0
        cur.append(f); cur_bytes += size
    if cur:
        work.append((d.name, cur))

    hits: Diags = {}
    with ThreadPoolExecutor(max_workers=min(8, max(1, len(work)))) as ex:
        for _proj, _n, _nd, samples, _slow, _failed in ex.map(_chunk_diags, work):
            for s in samples:
                path, _, rest = s.partition(":")
                line, _, _msg = rest.partition(":")
                try:
                    hits.setdefault(_rel(path, d), set()).add((int(line), ""))
                except ValueError:
                    continue
    return hits


TOOLS = [
    ("pastalean", "typeinfer", run_pastalean),
    ("mypy", "mypy", run_mypy),
    ("pyright", "pyright", run_pyright),
    ("pyrefly", "pyrefly", run_pyrefly),
    ("ty", "ty", run_ty),
    ("zuban", "zuban", run_zuban),
]


# ---------------------------------------------------------------------------- sweep

def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("corpus", type=Path, help="the directory `primer.py fetch` wrote")
    ap.add_argument("-o", "--out", type=Path, required=True, help="where to build mut/ and results")
    ap.add_argument("--tools", default=None)
    ap.add_argument("--limit", type=int, help="only the first N projects (smoke test)")
    ap.add_argument("--reuse", action="store_true", help="do not rebuild mut/")
    args = ap.parse_args()

    paths_of = project_paths(args.corpus / "projects.py")
    projects = sorted(p for p in args.corpus.iterdir()
                      if p.is_dir() and not p.name.startswith("."))[: args.limit]
    args.out.mkdir(parents=True, exist_ok=True)
    mut_root = args.out / "mut"
    man_path = args.out / "manifest.json"

    if args.reuse and man_path.exists():
        manifest = json.loads(man_path.read_text())
    else:
        mut_root.mkdir(parents=True, exist_ok=True)
        manifest = []
        t0 = time.time()
        for i, proj in enumerate(projects, 1):
            manifest += mutate_tree(proj, mut_root / proj.name, proj.name,
                                    paths_of.get(proj.name, ["."]))
            if i % 20 == 0:
                print(f"  mutated {i}/{len(projects)} projects, {time.time()-t0:.0f}s", flush=True)
        man_path.write_text(json.dumps(manifest, indent=2))
    print(f"{len(manifest)} mutants over {len({m['project'] for m in manifest})} projects\n",
          flush=True)

    by_project: dict[str, list[dict]] = {}
    for m in manifest:
        by_project.setdefault(m["project"], []).append(m)

    wanted = set(args.tools.split(",")) if args.tools else None
    rows, results = [], {}
    for name, binary, runner in TOOLS:
        if wanted and name not in wanted:
            continue
        exe = _exe(binary) if name != "pastalean" else "-"
        if exe is None:
            print(f"  (skipping {name}: not installed)", file=sys.stderr)
            continue

        caught = scored = flagged_files = clean_files = 0
        dropped: list[str] = []
        per_mutant: dict[str, bool] = {}
        t0 = time.time()
        for proj, muts in sorted(by_project.items()):
            pp = paths_of.get(proj, ["."])
            clean = runner(exe, args.corpus / proj, pp)
            dirty = runner(exe, mut_root / proj, pp)
            if clean is None or dirty is None:
                dropped.append(proj)
                continue
            for m in muts:
                key = m["id"]
                new = dirty.get(key, set()) - clean.get(key, set())
                per_mutant[f"{proj}/{key}"] = bool(new)
                caught += bool(new)
                scored += 1
                clean_files += 1
                flagged_files += bool(clean.get(key))
        elapsed = time.time() - t0
        rows.append((name, caught, scored, flagged_files, clean_files, len(dropped), elapsed))
        results[name] = {"caught": caught, "scored": scored,
                         "originals_with_errors": flagged_files,
                         "originals": clean_files, "dropped_projects": dropped,
                         "seconds": round(elapsed, 1), "per_mutant": per_mutant}
        print(f"  {name}: {caught}/{scored} caught, {flagged_files}/{clean_files} originals with "
              f"errors, {len(dropped)} projects dropped ({elapsed:.0f}s)", file=sys.stderr, flush=True)

    print(f"\nmypy_primer differential recall; caught = the mutated file gains a (line, rule) "
          f"diagnostic its original lacks\n")
    print(f"| {'Tool':<10} | {'Caught':>15} | {'Errors on originals':>21} | {'Time':>8} |")
    print(f"|{'-'*12}|{'-'*17}|{'-'*23}|{'-'*10}|")
    for name, c, s, fl, cl, _dr, el in sorted(rows, key=lambda r: -(r[1] / max(r[2], 1))):
        print(f"| {name:<10} | {c:>6} ({100*c/max(s,1):5.1f}%) | "
              f"{fl:>7}/{cl} ({100*fl/max(cl,1):5.1f}%) | {el:>7.0f}s |")

    (args.out / "results.json").write_text(json.dumps(
        {"mutants": len(manifest), "projects": len(by_project), "tools": results}, indent=2))
    print(f"\nresults -> {args.out / 'results.json'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

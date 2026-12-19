"""`pastalean libraries vendor|build`: Python-module libraries translated from pinned CPython sources.

    Libraries/<lib>/source/<module>.py     the CPython file, copied as-is by `vendor`; never edited
    Libraries/<lib>/source/patch.diff      optional: minimal edits the translator needs, each justified
    Libraries/<lib>/source/manifest.json   CPython version and the SHA-256 of every vendored file
    Libraries/<lib>/Generated/<Mod>.lean   `build` output, in namespace `Libraries.<lib>`; never edited

`build` refuses a vendored file whose hash no longer matches the manifest: edits go in `patch.diff`, so
the CPython source and PastaLean's changes to it stay separate and reviewable.
"""

from __future__ import annotations

import ast
import hashlib
import json
import platform
import shutil
import subprocess
import sysconfig
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

from .paths import LIBRARIES_DIR


@dataclass
class BuildResult:
    lib: str
    module: str
    out: Path | None = None
    ok: bool = False
    error: str | None = None
    unsupported: list[str] = field(default_factory=list)


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_dir(lib: str) -> Path:
    return LIBRARIES_DIR / lib / "source"


def vendor(lib: str, modules: list[str]) -> Path:
    """Copy CPython's `<module>.py` files (from this interpreter's standard library) into the library's
    `source/` directory and record them in its manifest."""
    stdlib = Path(sysconfig.get_paths()["stdlib"])
    dest = source_dir(lib)
    dest.mkdir(parents=True, exist_ok=True)
    manifest_path = dest / "manifest.json"
    manifest = json.loads(manifest_path.read_text()) if manifest_path.exists() else {"files": {}}
    manifest["cpython"] = platform.python_version()
    for mod in modules:
        src = stdlib / (mod.replace(".", "/") + ".py")
        if not src.exists():
            raise FileNotFoundError(f"no pure-Python source for {mod!r} at {src}")
        target = dest / src.name
        shutil.copyfile(src, target)
        manifest["files"][src.name] = _sha256(target)
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    return manifest_path


class _LibraryShape(ast.NodeTransformer):
    """What a library module translates without: its `if __name__ == "__main__":` self-test block, and
    the functions the manifest excludes (`exclude`: not translatable yet, kept hand-written)."""

    def __init__(self, exclude: list[str] | None = None):
        self.exclude = set(exclude or [])

    def visit_Module(self, node: ast.Module):
        node.body = [s for s in node.body if not _is_main_guard(s)
                     and not (isinstance(s, ast.FunctionDef) and s.name in self.exclude)]
        return node


def _is_main_guard(s: ast.stmt) -> bool:
    t = s.test if isinstance(s, ast.If) else None
    return (isinstance(t, ast.Compare) and isinstance(t.left, ast.Name) and t.left.id == "__name__"
            and len(t.comparators) == 1 and isinstance(t.comparators[0], ast.Constant)
            and t.comparators[0].value == "__main__")


class _Specialize(ast.NodeTransformer):
    """One variant of a function taking `param=None`: `param is None` known (`none=True`: the parameter
    is dropped) or known false. Tests on it are folded and the dead branches removed."""

    def __init__(self, param: str, none: bool, keyed: dict[str, str]):
        self.param, self.none, self.keyed = param, none, keyed

    def _is_test(self, t: ast.expr) -> bool | None:
        if (isinstance(t, ast.Compare) and len(t.ops) == 1 and isinstance(t.left, ast.Name)
                and t.left.id == self.param and isinstance(t.comparators[0], ast.Constant)
                and t.comparators[0].value is None):
            if isinstance(t.ops[0], ast.Is):
                return self.none
            if isinstance(t.ops[0], ast.IsNot):
                return not self.none
        return None

    def visit_If(self, node: ast.If):
        self.generic_visit(node)
        v = self._is_test(node.test)
        if v is None:
            return node
        return (node.body if v else node.orelse) or [ast.Pass()]

    def visit_IfExp(self, node: ast.IfExp):
        self.generic_visit(node)
        v = self._is_test(node.test)
        return node if v is None else (node.body if v else node.orelse)

    def visit_Call(self, node: ast.Call):
        self.generic_visit(node)
        # a call passing `param=` goes to the keyed variant of its callee
        if (isinstance(node.func, ast.Name) and node.func.id in self.keyed
                and any(k.arg == self.param for k in node.keywords)):
            node.func = ast.copy_location(ast.Name(self.keyed[node.func.id], ast.Load()), node.func)
        return node


def _optional_inner(ann: ast.expr | None) -> ast.expr | None:
    """`X` of `X | None` / `Optional[X]`."""
    if isinstance(ann, ast.BinOp) and isinstance(ann.op, ast.BitOr):
        for a, b in ((ann.left, ann.right), (ann.right, ann.left)):
            if isinstance(b, ast.Constant) and b.value is None:
                return a
    if isinstance(ann, ast.Subscript) and getattr(ann.value, "id", None) == "Optional":
        return ann.slice
    return ann


def _callable_subst(ann: ast.expr | None) -> dict[str, str]:
    """`{K: T}` for `Callable[[T], K]`: without the callable, its result type is its argument type."""
    if (isinstance(ann, ast.Subscript) and getattr(ann.value, "id", None) == "Callable"
            and isinstance(ann.slice, ast.Tuple) and len(ann.slice.elts) == 2
            and isinstance(ann.slice.elts[0], ast.List) and len(ann.slice.elts[0].elts) == 1
            and isinstance(ann.slice.elts[0].elts[0], ast.Name) and isinstance(ann.slice.elts[1], ast.Name)):
        return {ann.slice.elts[1].id: ann.slice.elts[0].elts[0].id}
    return {}


def _params_with_none_default(fn: ast.FunctionDef, param: str) -> bool:
    a = fn.args
    pos = a.args[len(a.args) - len(a.defaults):]
    for arg, d in list(zip(pos, a.defaults)) + list(zip(a.kwonlyargs, a.kw_defaults)):
        if arg.arg == param and isinstance(d, ast.Constant) and d.value is None:
            return True
    return False


def specialize_none(tree: ast.Module, param: str) -> ast.Module:
    """Split each top-level function with `param=None` into `f` (no `param`; `param is None`) and
    `f_<param>` (`param` required; not `None`), so each variant has one static type: `bisect`'s
    `key=None` compares elements to `x` directly, a `key` compares `key(element)` (`docs/libraries.md`)."""
    fns = [s for s in tree.body if isinstance(s, ast.FunctionDef) and _params_with_none_default(s, param)]
    keyed = {fn.name: f"{fn.name}_{param}" for fn in fns}
    out: list[ast.stmt] = []
    for s in tree.body:
        if s not in fns:
            out.append(_Specialize(param, True, keyed).visit(s) if isinstance(s, ast.FunctionDef) else s)
            continue
        a = s.args
        ann = next(x.annotation for x in a.args + a.kwonlyargs if x.arg == param)
        inner = _optional_inner(ann)
        subst = _callable_subst(inner)
        # `f`: drop the parameter; its callable's result type becomes its argument type
        plain = _Specialize(param, True, keyed).visit(ast.parse(ast.unparse(s)).body[0])
        pa = plain.args
        keep = [(x, d) for x, d in zip(pa.args[len(pa.args) - len(pa.defaults):], pa.defaults) if x.arg != param]
        pa.args = [x for x in pa.args if x.arg != param]
        pa.defaults = [d for _, d in keep]
        kw = [(x, d) for x, d in zip(pa.kwonlyargs, pa.kw_defaults) if x.arg != param]
        pa.kwonlyargs, pa.kw_defaults = [x for x, _ in kw], [d for _, d in kw]
        if subst:
            class _Sub(ast.NodeTransformer):
                def visit_Name(self, n):
                    return ast.copy_location(ast.Name(subst.get(n.id, n.id), n.ctx), n)
            for x in pa.args + pa.kwonlyargs:
                if x.annotation is not None:
                    x.annotation = _Sub().visit(x.annotation)
            if plain.returns is not None:
                plain.returns = _Sub().visit(plain.returns)
        # `f_<param>`: the parameter is a value, never `None`
        withp = _Specialize(param, False, keyed).visit(ast.parse(ast.unparse(s)).body[0])
        withp.name = keyed[s.name]
        wa = withp.args
        px = next(x for x in wa.args + wa.kwonlyargs if x.arg == param)
        px.annotation = inner
        # a required positional parameter, after the other required ones (callers pass it by name)
        if px in wa.kwonlyargs:
            i = wa.kwonlyargs.index(px)
            wa.kwonlyargs.pop(i)
            wa.kw_defaults.pop(i)
        else:
            i = wa.args.index(px)
            first_default = len(wa.args) - len(wa.defaults)
            wa.args.pop(i)
            if i >= first_default:
                wa.defaults.pop(i - first_default)
        wa.args.insert(len(wa.args) - len(wa.defaults), px)
        out += [ast.fix_missing_locations(plain), ast.fix_missing_locations(withp)]
    tree.body = out
    return tree


def _library_lean(lean: str, lib: str, module: str, cpython: str, digest: str) -> str:
    """The translation as a library module: namespace `Libraries.<lib>`, no import of the `Libraries`
    umbrella (which imports this module), and a banner naming its source."""
    out = []
    for line in lean.splitlines():
        if line in ("import Libraries", "open Libraries") or line.startswith("open Libraries."):
            continue
        if line == "namespace PastaLean.User.Root":
            line = f"namespace Libraries.{lib}"
        elif line == "end PastaLean.User.Root":
            line = f"end Libraries.{lib}"
        out.append(line)
    banner = (f"/-! Generated by `pastalean libraries build {lib}` from CPython {cpython} `{module}`\n"
              f"(sha256 {digest[:16]}…). Do not edit: change the source's `patch.diff` and rebuild. -/\n")
    body = "\n".join(out)
    i = body.find("\n\n")
    return body[:i + 1] + "\n" + banner + body[i + 1:] + ("\n" if not body.endswith("\n") else "")


def build(lib: str, *, check: bool = True, session=None) -> list[BuildResult]:
    """Translate every vendored module of `lib` into `Libraries/<lib>/Generated/<Mod>.lean`."""
    from .api import Session
    from .backend.lean import compile_check

    src = source_dir(lib)
    manifest = json.loads((src / "manifest.json").read_text())
    results: list[BuildResult] = []
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name, digest in manifest["files"].items():
            if _sha256(src / name) != digest:
                results.append(BuildResult(lib, name, error=f"{name} differs from the vendored CPython "
                                           "source: put edits in patch.diff instead"))
                return results
            shutil.copyfile(src / name, work / name)
        patch = src / "patch.diff"
        if patch.exists():
            p = subprocess.run(["patch", "-p1", "-d", str(work), "-i", str(patch)], capture_output=True, text=True)
            if p.returncode != 0:
                results.append(BuildResult(lib, "patch.diff", error=p.stdout + p.stderr))
                return results
        own = session is None
        sess = session or Session(target="command", mode="both", prove_asserts=False, best_effort=False)
        try:
            for name, digest in manifest["files"].items():
                path = work / name
                tree = _LibraryShape(manifest.get("exclude")).visit(ast.parse(path.read_text()))
                for param in manifest.get("specialize_none", []):
                    tree = specialize_none(tree, param)
                path.write_text(ast.unparse(tree) + "\n")
                res = sess.translate_file(path)
                mod = Path(name).stem
                r = BuildResult(lib, name, unsupported=list(res.unsupported))
                if not res.ok or res.lean_code is None:
                    r.error = res.error
                    results.append(r)
                    continue
                lean = _library_lean(res.lean_code, lib, name, manifest["cpython"], digest)
                out = LIBRARIES_DIR / lib / "Generated" / f"{mod[:1].upper()}{mod[1:].lstrip('_')}.lean"
                out.parent.mkdir(parents=True, exist_ok=True)
                out.write_text(lean)
                r.out = out
                if check:
                    c = compile_check(lean)
                    r.ok, r.error = c.ok, (None if c.ok else (c.stdout + c.stderr).strip())
                else:
                    r.ok = True
                results.append(r)
        finally:
            if own:
                sess.close()
    return results


# --- differential test against CPython -------------------------------------------------------------

_KEYS = ["lambda v: -v", "lambda v: v % 3"]


def _annotation_value(ann: ast.expr | None, rng, tvars: set[str]) -> str:
    """Python source of a random value of the annotated type (type variables are ints)."""
    if ann is None:
        return str(rng.randint(-3, 9))
    inner = _optional_inner(ann)
    if inner is not ann:
        return "None" if rng.random() < 0.4 else _annotation_value(inner, rng, tvars)
    if isinstance(ann, ast.Name):
        if ann.id in ("int",) or ann.id in tvars:
            return str(rng.randint(-3, 9))
        if ann.id == "str":
            return repr(rng.choice(["", "a", "b", "ab", "ba"]))
        if ann.id == "bool":
            return rng.choice(["True", "False"])
    if isinstance(ann, ast.Subscript):
        head = getattr(ann.value, "id", None)
        if head in ("list", "List"):
            xs = [int(_annotation_value(ann.slice, rng, tvars)) for _ in range(rng.randint(0, 6))]
            return repr(sorted(xs) if rng.random() < 0.7 else xs)
        if head == "Callable":
            return rng.choice(_KEYS)
    return str(rng.randint(-3, 9))


def _test_calls(tree: ast.Module, param: str | None, n: int, seed: int) -> list[tuple[str, str]]:
    """`(program call, CPython call)` pairs: random calls of every public function of the specialised
    module; a keyed variant `f_<param>` is CPython's `f(…, <param>=…)`."""
    import random
    rng = random.Random(seed)
    tvars = {t.targets[0].id for t in tree.body if isinstance(t, ast.Assign) and isinstance(t.value, ast.Call)
             and getattr(t.value.func, "id", None) == "TypeVar"}
    calls = []
    for fn in tree.body:
        if not isinstance(fn, ast.FunctionDef) or fn.name.startswith("_"):
            continue
        keyed = bool(param) and fn.name.endswith(f"_{param}")
        base = fn.name[: -len(param) - 1] if keyed else fn.name
        a = fn.args
        first_default = len(a.args) - len(a.defaults)
        for _ in range(n):
            args, kwargs = [], []
            for i, x in enumerate(a.args):
                v = _annotation_value(x.annotation, rng, tvars)
                if i < first_default:
                    (kwargs if keyed and x.arg == param else args).append((x.arg, v))
                elif rng.random() < 0.5:
                    kwargs.append((x.arg, v))
            prog = ", ".join([v for _, v in args] + [f"{k}=({v})" for k, v in kwargs])
            ref = ", ".join([v for _, v in args] + [f"{k}=({v})" for k, v in kwargs])
            calls.append((f"{fn.name}({prog})", f"_m.{base}({ref})"))
    return calls


def _harness(calls: list[str], exc_type: bool = False) -> str:
    """A `main` running each call, printing its result and its list arguments afterwards (in-place
    mutation), or that it raised (with the exception's type when `exc_type`)."""
    lines = ["def main():"]
    for k, c in enumerate(calls):
        call = ast.parse(c, mode="eval").body
        binds, args = [], []
        for j, a in enumerate(call.args):
            if isinstance(a, ast.List):
                v = f"_v{k}_{j}"
                # the harness instantiates type variables at `int`; an empty literal needs that said
                binds.append(f"    {v}: list[int] = {ast.unparse(a)}")
                args.append(ast.Name(v, ast.Load()))
            else:
                args.append(a)
        call.args = args
        shown = [a.id for a in args if isinstance(a, ast.Name) and a.id.startswith("_v")]
        lines += binds + ["    try:", f"        _r{k} = {ast.unparse(call)}",
                          f"        print({', '.join([f'_r{k}'] + shown)})",
                          "    except Exception as e:" if exc_type else "    except Exception:",
                          "        print('raise', type(e).__name__)" if exc_type else "        print('raise')"]
    return "\n".join(lines) + "\n\n\nif __name__ == \"__main__\":\n    main()\n"


def test(lib: str, *, n: int = 8, seed: int = 0, session=None) -> tuple[list[str], list[str]]:
    """Differential test of `lib`'s translation against CPython: random calls run through the translated
    (specialised) source and through CPython's own module. Returns the mismatches (empty: agreement) and
    the known gaps (CPython raised `IndexError`/`KeyError` where the runnable twin only records a
    runtime error)."""
    import sys
    from .api import Session
    from .backend.lean import run_program

    src = source_dir(lib)
    manifest = json.loads((src / "manifest.json").read_text())
    params = manifest.get("specialize_none", [])
    problems, gaps = [], []
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name in manifest["files"]:
            shutil.copyfile(src / name, work / name)
        if (src / "patch.diff").exists():
            subprocess.run(["patch", "-p1", "-d", str(work), "-i", str(src / "patch.diff")],
                           capture_output=True, check=True)
        own = session is None
        sess = session or Session(target="command", mode="run", best_effort=False)
        try:
            for name in manifest["files"]:
                tree = _LibraryShape(manifest.get("exclude")).visit(ast.parse((work / name).read_text()))
                for p in params:
                    tree = specialize_none(tree, p)
                calls = _test_calls(tree, params[0] if params else None, n, seed)
                prog = ast.unparse(tree) + "\n\n\n" + _harness([c for c, _ in calls])
                ref = f"import {Path(name).stem} as _m\n\n\n" + _harness([r for _, r in calls], exc_type=True)
                (work / "prog.py").write_text(prog)
                (work / "ref.py").write_text(ref)
                expected = subprocess.run([sys.executable, str(work / "ref.py")], capture_output=True,
                                          text=True, cwd=str(work.parent)).stdout.splitlines()
                res = sess.translate_file(work / "prog.py", mode="run")
                if not res.ok:
                    problems.append(f"{name}: test program does not translate: {res.error}")
                    continue
                run = run_program(res.lean_code)
                got = run.stdout.splitlines()
                if not run.ok:
                    problems.append(f"{name}: test program failed: {run.stderr[-2000:]}")
                for (c, r), e, g in zip(calls, expected, got):
                    if e == g or (e.startswith("raise") and g == "raise"):
                        continue
                    if e in ("raise IndexError", "raise KeyError"):
                        # the runnable twin records an out-of-range access as a runtime error and goes on
                        gaps.append(f"{name}: {c}  CPython {e!r}  Lean {g!r}")
                        continue
                    problems.append(f"{name}: {c}  CPython {e!r}  Lean {g!r}")
                if len(got) != len(expected):
                    problems.append(f"{name}: {len(expected)} results from CPython, {len(got)} from Lean")
        finally:
            if own:
                sess.close()
    return problems, gaps

"""Building and loading a PastaLean program as a CPython extension module.

`load("calc.py")` translates the Python to Lean, links the import closure into a Nerodia
extension, and returns the imported module. The functions on it are ordinary C functions: Python
calls them directly, with no serialisation in between.

Run `demo/run_demo.py` to see it work. Note that CPython can load one build of the
extension per process, so every program you need must be named in one `load` call.
"""

import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

PKG = Path(__file__).resolve().parent
REPO = PKG.parent.parent
GEN_DIR = PKG / "PastaFFI" / "Gen"
ROOT_MODULE = PKG / "PastaFFI.lean"
STAGE = PKG / ".lake" / "build" / "ext"

NAMESPACE = re.compile(r"^namespace\s+(\S+)", re.M)
# A translated module's runnable twins carry this suffix; plain Lean has no such names.
RUNNABLE = re.compile(r"^(?:partial\s+)?def\s+\S+'rn\b", re.M)


class BuildError(RuntimeError):
    pass


def _env():
    # Nerodia compiles against the interpreter that will load the result, so they must agree.
    env = dict(os.environ)
    env["PYTHON3"] = sys.executable
    return env


def _run(cmd, what, stdout=None):
    capture = subprocess.PIPE if stdout is None else stdout
    r = subprocess.run(cmd, cwd=str(PKG), stdout=capture, stderr=subprocess.PIPE, env=_env())
    if r.returncode != 0:
        # Lake reports compile errors on stdout, so a failure has to show both streams.
        out = (r.stdout or b"").decode(errors="replace") if stdout is None else ""
        detail = "\n".join(x for x in (out, r.stderr.decode(errors="replace")) if x.strip())
        raise BuildError("%s failed:\n%s" % (what, detail[-4000:]))
    return r


def _say(quiet, msg):
    if not quiet:
        print("pastaffi: " + msg, file=sys.stderr)


def _module_stem(path):
    """A Lean module name from a file name: `my_calc.py` becomes `MyCalc`."""
    return "".join(p[:1].upper() + p[1:] for p in re.split(r"[^0-9A-Za-z]+", path.stem) if p)


def translate(py_path, quiet=False):
    """Translates a Python file to Lean, returning the path written."""
    py_path = Path(py_path).resolve()
    GEN_DIR.mkdir(parents=True, exist_ok=True)
    out = GEN_DIR / (_module_stem(py_path) + ".lean")
    _say(quiet, "translating %s" % py_path.name)
    exe = ["pastalean"] if shutil.which("pastalean") else ["uv", "run", "pastalean"]
    with open(out, "wb") as fh:
        r = subprocess.run(exe + ["translate", str(py_path), "--target", "command"],
                           cwd=str(REPO), stdout=fh, stderr=subprocess.PIPE)
    if r.returncode != 0:
        raise BuildError("pastalean translate failed:\n%s" % r.stderr.decode(errors="replace"))
    if not out.stat().st_size:
        raise BuildError("pastalean translate produced nothing for %s" % py_path)
    return out


def write_root(lean_paths, module, names=None, quiet=False):
    """Writes the module that carries `py_module` and publishes the programs' declarations.

    Nerodia's `@[py_module_fn]` is refused on an imported declaration, so the wrappers have to be
    written here rather than beside the program they wrap.
    """
    imports, namespaces = [], []
    for p in lean_paths:
        imports.append("import PastaFFI.Gen." + p.stem)
        text = p.read_text()
        if not RUNNABLE.search(text):
            continue
        for ns in NAMESPACE.findall(text):
            if ns not in namespaces:
                namespaces.append(ns)
    if not namespaces and not names:
        raise BuildError(
            "no runnable declarations in %s; pass names=[...] to export declarations by name"
            % ", ".join(p.name for p in lean_paths))
    exports = ["#py_export_rn " + ns for ns in namespaces]
    if names:
        exports.append("#py_export_lean " + " ".join(names))
    body = ["import PastaFFI.Export"] + imports + [
        "", "/-! Written by `nerodia_ffi.load`. Edits are overwritten. -/", "",
        "open scoped Nerodia", "open PastaFFI", "",
        'py_module "%s"' % module, ""] + exports + [""]
    ROOT_MODULE.write_text("\n".join(body))
    _say(quiet, "exporting " + ", ".join(namespaces + list(names or [])))


def _stage(module, quiet):
    """Lays the built extension out as an importable package and returns its parent directory."""
    out = json.loads(_run(["lake", "query", "+PastaFFI:nerodiaExt"], "lake query").stdout)
    dest = STAGE / out["name"]
    shutil.rmtree(dest, ignore_errors=True)
    (dest / "_lean.libs").mkdir(parents=True)
    shutil.copyfile(out["lib"], dest / "_lean.abi3.so")
    shutil.copyfile(out["pyi"], dest / "__init__.pyi")
    (dest / "__init__.py").write_text("from ._lean import *  # noqa: F401,F403\n")
    for lib in out["libs"]:
        shutil.copyfile(lib, dest / "_lean.libs" / Path(lib).name)
    _say(quiet, "staged %s at %s" % (out["name"], dest))
    return STAGE, out["name"]


def build(sources, module="pastaffi", names=None, quiet=False):
    """Builds the extension for `sources` and returns `(directory, module name)`.

    Each source is a `.py` file, which is translated first, or a `.lean` file, which is used as is.
    `names` publishes Lean declarations that carry no `'rn` suffix, which is how Lean that
    PastaLean did not write crosses.
    """
    sources = [Path(s).resolve() for s in sources]
    for s in sources:
        if not s.exists():
            raise BuildError("no such file: %s" % s)
        if s.suffix not in (".py", ".lean"):
            raise BuildError("expected a .py or .lean file, got %s" % s.name)

    GEN_DIR.mkdir(parents=True, exist_ok=True)
    lean_paths = []
    for s in sources:
        if s.suffix == ".py":
            lean_paths.append(translate(s, quiet))
        else:
            dest = GEN_DIR / (_module_stem(s) + ".lean")
            if dest.resolve() != s:
                shutil.copyfile(s, dest)
            lean_paths.append(dest)

    write_root(lean_paths, module, names, quiet)
    _say(quiet, "linking (first time takes a few minutes; after that about a second)")
    r = _run(["lake", "build", "+PastaFFI:nerodiaExt"], "lake build")
    # A name published under a different one is reported by the Lean side as a build warning.
    for line in r.stdout.decode(errors="replace").splitlines():
        if line.startswith("warning:"):
            _say(quiet, line)
    return _stage(module, quiet)


def load(*sources, module="pastaffi", names=None, quiet=False):
    """Builds `sources` and imports the resulting extension module."""
    directory, name = build(sources, module=module, names=names, quiet=quiet)
    if str(directory) not in sys.path:
        sys.path.insert(0, str(directory))
    if name in sys.modules:
        raise RuntimeError(
            "%s is already loaded in this process and CPython cannot replace it. "
            "Load every program you need in one call." % name)
    return __import__(name)


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("sources", nargs="+", help=".py programs and .lean files to publish")
    ap.add_argument("--names", nargs="*", default=None,
                    help="Lean declarations to publish by name")
    ap.add_argument("--module", default="pastaffi", help="the Python module name to build")
    args = ap.parse_args()
    directory, name = build(args.sources, module=args.module, names=args.names)
    print("%s\n%s" % (directory, name))

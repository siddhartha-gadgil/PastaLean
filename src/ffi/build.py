"""Turning a Python or Lean source file into a loadable shared object.

`pastalean.ffi.load` calls this; it is separate only so the build steps can be read on their own.
The work is: get Lean source into the package, write the module that exports it, and let Lake link
the import closure.
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

from ..paths import FFI_DIR, REPO_ROOT

PKG = FFI_DIR
REPO = REPO_ROOT
SO = PKG / ".lake" / "build" / "ir" / "PastaFFI.pasta.so"
SHIM = PKG / "libpastashim.so"
GEN_DIR = PKG / "PastaFFI" / "Gen"
GENERATED = PKG / "PastaFFI" / "Generated.lean"
STAMP = PKG / ".lake" / "pastaffi-stamp.json"

NAMESPACE = re.compile(r"^namespace\s+(\S+)", re.M)
# A translated module's runnable twins carry this suffix; plain Lean has no such names.
RUNNABLE = re.compile(r"^(?:partial\s+)?def\s+\S+'rn\b", re.M)


class BuildError(RuntimeError):
    pass


def _run(cmd, cwd, what, stdout=None):
    # Lake reports compile errors on stdout, so a failure has to show both streams.
    capture = subprocess.PIPE if stdout is None else stdout
    r = subprocess.run(cmd, cwd=str(cwd), stdout=capture, stderr=subprocess.PIPE)
    if r.returncode != 0:
        out = (r.stdout or b"").decode(errors="replace") if stdout is None else ""
        detail = "\n".join(x for x in (out, r.stderr.decode(errors="replace")) if x.strip())
        raise BuildError("%s failed:\n%s" % (what, detail[-4000:]))
    return r


def _say(quiet, msg):
    if not quiet:
        print("pastalean: " + msg, file=sys.stderr)


def translate(py_path, quiet=False):
    """Translates a Python file to Lean, returning the path written."""
    py_path = Path(py_path).resolve()
    GEN_DIR.mkdir(parents=True, exist_ok=True)
    out = GEN_DIR / (_module_stem(py_path) + ".lean")
    _say(quiet, "translating %s" % py_path.name)
    exe = ["pastalean"] if shutil.which("pastalean") else ["uv", "run", "pastalean"]
    with open(out, "wb") as fh:
        _run(exe + ["translate", str(py_path), "--target", "command"],
             cwd=REPO, what="pastalean translate", stdout=fh)
    if not out.stat().st_size:
        raise BuildError("pastalean translate produced nothing for %s" % py_path)
    return out


def _module_stem(path):
    """A Lean module name from a file name: `my_calc.py` becomes `MyCalc`."""
    return "".join(p[:1].upper() + p[1:] for p in re.split(r"[^0-9A-Za-z]+", path.stem) if p)


def write_generated(lean_paths, names=None, quiet=False):
    """Writes the module that imports the given programs and publishes their declarations.

    A source holding runnable (`'rn`) declarations is a PastaLean translation, and its namespaces
    are swept. Anything in `names` is published by name, which is how Lean that PastaLean did not
    write crosses. Both may appear at once, so a Python program and a Lean one load together.
    """
    imports, namespaces = [], []
    for p in lean_paths:
        imports.append("import PastaFFI.Gen." + p.stem)
        if not RUNNABLE.search(p.read_text()):
            continue
        for ns in NAMESPACE.findall(p.read_text()):
            if ns not in namespaces:
                namespaces.append(ns)
    if not namespaces and not names:
        raise BuildError(
            "no runnable declarations in %s; pass names=[...] to export declarations by name"
            % ", ".join(p.name for p in lean_paths))
    exports = ["#export_rn " + ns for ns in namespaces]
    if names:
        exports.append("#export_lean " + " ".join(names))
    body = ["import PastaFFI.Export"] + imports + [
        "", "/-! Written by `pastalean.ffi.load`. Edits are overwritten. -/", "",
        "open PastaLean.FFI", ""] + exports + [""]
    GENERATED.write_text("\n".join(body))
    _say(quiet, "exporting " + ", ".join(namespaces + list(names or [])))


def build_shim(quiet=False):
    """Builds the C shim Python binds through, if it is missing or older than its source."""
    src = PKG / "shim.c"
    if SHIM.exists() and SHIM.stat().st_mtime >= src.stat().st_mtime:
        return SHIM
    _say(quiet, "building the C shim")
    sysroot = _run(["lake", "env", "printenv", "LEAN_SYSROOT"], PKG, "lake env",
                   stdout=subprocess.PIPE).stdout.decode().strip()
    # The toolchain's own clang and leanc carry no libc headers, so the system compiler is used.
    # Unresolved symbols are correct here: the loader opens the Lean object with RTLD_GLOBAL first.
    _run(["cc", "-shared", "-fPIC", "-D_GNU_SOURCE", "-I", sysroot + "/include", str(src),
          "-o", str(SHIM), "-Wl,--unresolved-symbols=ignore-all"], PKG, "cc")
    return SHIM


def _fingerprint(sources):
    h = hashlib.sha256()
    for p in sorted(sources):
        h.update(str(p).encode())
        h.update(Path(p).read_bytes())
    return h.hexdigest()


def prepare(sources, names=None, rebuild=False, quiet=False):
    """Builds whatever is needed for `sources` and returns the shared object to load.

    Each source is a `.py` file, which is translated first, or a `.lean` file, which is used as is.
    A build is skipped when the sources are unchanged since the last one.
    """
    sources = [Path(s).resolve() for s in sources]
    for s in sources:
        if not s.exists():
            raise BuildError("no such file: %s" % s)
        if s.suffix not in (".py", ".lean"):
            raise BuildError("expected a .py or .lean file, got %s" % s.name)

    mark = _fingerprint(sources) + ":" + ",".join(sorted(names or []))
    if not rebuild and SO.exists() and STAMP.exists():
        try:
            if json.loads(STAMP.read_text()).get("fingerprint") == mark:
                _say(quiet, "already built")
                return SO, build_shim(quiet)
        except (ValueError, OSError):
            pass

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

    write_generated(lean_paths, names, quiet)
    _say(quiet, "linking (first time takes a few minutes; after that about a second)")
    _run(["lake", "build", "+PastaFFI:sharedLib"], PKG, "lake build")
    if not SO.exists():
        raise BuildError("lake reported success but %s is missing" % SO)
    STAMP.parent.mkdir(parents=True, exist_ok=True)
    STAMP.write_text(json.dumps({"fingerprint": mark,
                                 "sources": [str(s) for s in sources]}))
    return SO, build_shim(quiet)

"""Call Lean from Python over the PastaFFI C shim.

`load` returns a `Module` whose attributes are the Lean functions the shared object
exports; arguments and results cross as `PyLit` JSON. Standard library only.

    import pastalean_ffi
    m = pastalean_ffi.load(".lake/build/ir/PastaFFI.pasta.so")
    m.gcd(12, 18)
"""
import ctypes
import json
import warnings
import struct
import types
from fractions import Fraction
from pathlib import Path

__all__ = ["load", "Module", "PastaLeanError", "to_pylit", "from_pylit"]


class PastaLeanError(RuntimeError):
    """A call the Lean side reported as failed, or a result Python cannot represent."""


# Exception kinds the Lean side names in an `exc` PyLit, by the text before the colon.
_EXC_KINDS = {
    "IndexError": IndexError,
    "KeyError": KeyError,
    "ValueError": ValueError,
    "TypeError": TypeError,
    "ZeroDivisionError": ZeroDivisionError,
    "OverflowError": OverflowError,
    "StopIteration": StopIteration,
    "RecursionError": RecursionError,
    "ArithmeticError": ArithmeticError,
    "AssertionError": AssertionError,
    "AttributeError": AttributeError,
}


# ---------------------------------------------------------------- codec

def to_pylit(obj):
    """Encode a Python value as a PyLit JSON object (one key, named for the tag)."""
    # bool before int: in Python `isinstance(True, int)` is true.
    if isinstance(obj, bool):
        return {"bool": obj}
    if isinstance(obj, int):
        return {"int": obj}
    if isinstance(obj, str):
        return {"str": obj}
    if obj is None:
        return {"none": None}
    if isinstance(obj, float):
        return {"double": int.from_bytes(struct.pack("<d", obj), "little")}
    if isinstance(obj, Fraction):
        return {"rat": [obj.numerator, obj.denominator]}
    if isinstance(obj, list):
        return {"list": [to_pylit(x) for x in obj]}
    if isinstance(obj, tuple):
        return {"tuple": [to_pylit(x) for x in obj]}
    if isinstance(obj, (set, frozenset)):
        return {"set": [to_pylit(x) for x in obj]}
    if isinstance(obj, dict):
        return {"dict": [[to_pylit(k), to_pylit(v)] for k, v in obj.items()]}
    if isinstance(obj, BaseException):
        return {"exc": "%s: %s" % (type(obj).__name__, obj)}
    if isinstance(obj, types.SimpleNamespace):
        fields = {k: to_pylit(v) for k, v in vars(obj).items() if k != "__pasta_cls__"}
        return {"obj": {"cls": getattr(obj, "__pasta_cls__", "object"), "fields": fields}}
    raise TypeError("cannot encode %s as a PyLit" % type(obj).__name__)


def _pylit_exception(text):
    kind, _, message = text.partition(": ")
    cls = _EXC_KINDS.get(kind)
    return cls(message) if cls is not None else PastaLeanError(text)


def _pylit_callable(table, default):
    pairs = [(from_pylit(k), from_pylit(v)) for k, v in table]
    fallback = from_pylit(default)
    try:
        lookup = dict(pairs)
    except TypeError:
        # An unhashable key (a decoded list) forces a linear scan.
        def call(x):
            for k, v in pairs:
                if k == x:
                    return v
            return fallback
        return call
    return lambda x: lookup.get(x, fallback)


def from_pylit(j):
    """Decode a PyLit JSON object into a Python value.

    An `exc` PyLit decodes to an exception *instance*; the call layer raises it.
    """
    if not isinstance(j, dict) or len(j) != 1:
        raise PastaLeanError("not a PyLit: %r" % (j,))
    (tag, payload), = j.items()
    if tag in ("int", "str", "bool"):
        return payload
    if tag == "none":
        return None
    if tag == "float":
        k, e = payload
        # Exact: `k / 2 ** e` overflows the float division for a large `e`.
        return float(Fraction(k) / Fraction(2) ** e)
    if tag == "rat":
        n, d = payload
        return float(Fraction(n, d))
    if tag == "double":
        return struct.unpack("<d", int(payload).to_bytes(8, "little"))[0]
    if tag == "list":
        return [from_pylit(x) for x in payload]
    if tag == "tuple":
        return tuple(from_pylit(x) for x in payload)
    if tag == "set":
        return set(from_pylit(x) for x in payload)
    if tag == "dict":
        return {from_pylit(k): from_pylit(v) for k, v in payload}
    if tag == "obj":
        ns = types.SimpleNamespace(
            **{k: from_pylit(v) for k, v in payload.get("fields", {}).items()})
        ns.__pasta_cls__ = payload.get("cls", "object")
        return ns
    if tag == "exc":
        return _pylit_exception(payload)
    if tag == "fn":
        return _pylit_callable(payload.get("table", []), payload.get("default", {"none": None}))
    raise PastaLeanError("unknown PyLit tag %r" % (tag,))


# ---------------------------------------------------------------- loading

def _find_shim(so_path):
    from ..paths import FFI_DIR
    for candidate in (FFI_DIR / "libpastashim.so", so_path.parent / "libpastashim.so"):
        if candidate.exists():
            return candidate
    raise RuntimeError("no libpastashim.so in %s or beside %s" % (FFI_DIR, so_path.parent))


def load(source, *more, names=None, rebuild=False, quiet=False, shim_path=None):
    """Load a PastaLean program and return the `Module` its functions are reached through.

    `source` is a `.py` file, which is translated to Lean and built; a `.lean` file, which is built
    as is; or an already-built `.so`, which is loaded directly. Several sources may be given and are
    published together.

        m = load("calc.py")
        m.gcd(1071, 462)

    A PastaLean translation needs nothing else: its runnable (`'rn`) declarations are found by
    their names. Any other Lean works too, by naming the declarations to publish:

        m = load("Plain.lean", names=["Plain.sumSquares"])

    Building is skipped when the sources have not changed since the last load. Note that one
    process holds one program: loading a second replaces what a later `load` builds, but the Lean
    object already opened stays in the process.
    """
    sources = [Path(source)] + [Path(s) for s in more]
    if len(sources) == 1 and sources[0].suffix == ".so":
        return load_library(sources[0], shim_path)
    if any(s.suffix == ".so" for s in sources):
        raise RuntimeError("a .so is loaded on its own, not alongside source files")
    from . import build
    so_path, shim = build.prepare(sources, names=names, rebuild=rebuild, quiet=quiet)
    return load_library(so_path, shim_path or shim)


# What this process has already opened, keyed by path. A shared object stays mapped for the life
# of the process, so a second build of the same path cannot replace it.
_OPENED = {}


def load_library(so_path, shim_path=None):
    """Load an already-built Lean shared object and its C shim."""
    so_path = Path(so_path).resolve()
    if not so_path.exists():
        raise RuntimeError("no such Lean shared object: %s" % so_path)
    st = so_path.stat()
    seen = _OPENED.get(str(so_path))
    if seen is not None:
        if seen[0] == (st.st_dev, st.st_ino):
            return seen[1]
        raise RuntimeError(
            "%s has been rebuilt since this process opened it, so the Lean already mapped here "
            "cannot be replaced. Load every program you need in one call -- "
            "load('a.py', 'B.lean', names=[...]) -- or use a fresh process." % so_path)
    shim_path = Path(shim_path).resolve() if shim_path else _find_shim(so_path)
    # RTLD_GLOBAL: the shim's `pasta_call` / `pasta_names` bind to this object.
    ctypes.CDLL(str(so_path), mode=ctypes.RTLD_GLOBAL)
    lib = ctypes.CDLL(str(shim_path))

    lib.pasta_init.argtypes = []
    lib.pasta_init.restype = ctypes.c_int
    lib.pasta_call_c.argtypes = [ctypes.c_char_p, ctypes.c_char_p]
    lib.pasta_call_c.restype = ctypes.c_void_p   # not c_char_p: we free it ourselves
    lib.pasta_names_c.argtypes = []
    lib.pasta_names_c.restype = ctypes.c_void_p
    lib.pasta_free_c.argtypes = [ctypes.c_void_p]

    if lib.pasta_init() != 0:
        raise RuntimeError("Lean runtime initialisation failed (%s)" % so_path)
    module = Module(lib, so_path)
    _OPENED[str(so_path)] = ((st.st_dev, st.st_ino), module)
    return module




class Module:
    """The Lean functions one shared object exports, reached as attributes."""

    def __init__(self, lib, so_path):
        self._lib = lib
        self._path = Path(so_path)
        entries = self._exports()
        self._names = {e["name"]: e for e in entries}
        self._cache = {}
        self._warn_collisions(entries)

    @staticmethod
    def _warn_collisions(entries):
        """Warns about names two programs both wanted.

        The first source given keeps the short name; the other is registered under its full Lean
        path, so nothing is shadowed. Saying so matters because `m.gcd` otherwise silently means
        whichever program was listed first.
        """
        for e in entries:
            if "." not in e["name"]:
                continue
            short = e["qualified"].rsplit(".", 1)[-1]
            winner = next((w["qualified"] for w in entries if w["name"] == short), "another export")
            warnings.warn(
                "%s and %s are both exported as %r. %r is %s; reach the other with "
                "m.call(%r) or getattr(m, %r)."
                % (winner, e["qualified"], short, short, winner, e["name"], e["name"]),
                stacklevel=4)

    def _take(self, ptr):
        """Reads a string the shim allocated, and frees it."""
        if not ptr:
            raise RuntimeError("the shim returned no string")
        try:
            return ctypes.string_at(ptr).decode()
        finally:
            self._lib.pasta_free_c(ptr)

    def _exports(self):
        entries = json.loads(self._take(self._lib.pasta_names_c()))
        if not isinstance(entries, list):
            raise RuntimeError("pasta_names_c did not return a JSON array")
        return entries

    def call(self, name, *args):
        """Call one Lean function by name."""
        payload = json.dumps([to_pylit(a) for a in args])
        envelope = json.loads(self._take(self._lib.pasta_call_c(name.encode(), payload.encode())))
        if not envelope.get("ok"):
            raise PastaLeanError(envelope.get("error", "the Lean side reported no error text"))
        value = from_pylit(envelope["value"])
        if isinstance(value, BaseException):
            raise value
        return value

    def _bind(self, name):
        entry = self._names[name]
        arity = entry.get("arity")

        def fn(*args):
            if arity is not None and len(args) != arity:
                raise TypeError("%s() takes %d argument(s), got %d" % (name, arity, len(args)))
            return self.call(name, *args)

        fn.__name__ = name
        fn.__qualname__ = name
        fn.__doc__ = entry.get("doc") or "Lean declaration %s." % entry.get("qualified", name)
        return fn

    def __getattr__(self, name):
        # Membership first, not the leading underscore: a declaration in no Lean namespace is
        # registered as `_root_.name`, which must stay reachable through getattr.
        names = self.__dict__.get("_names")
        if names is None or name not in names:
            path = self.__dict__.get("_path")
            raise AttributeError("%s exports no %r" % (path.name if path else "the module", name))
        if name not in self._cache:
            self._cache[name] = self._bind(name)
        return self._cache[name]

    def __dir__(self):
        return sorted(set(list(self._names) + ["call"] + list(super().__dir__())))

    def __repr__(self):
        return "<pastalean.ffi.Module %s: %d export(s)>" % (self._path.name, len(self._names))

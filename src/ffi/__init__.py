"""Calling PastaLean's generated Lean from Python.

    from pastalean.ffi import load

    m = load("calc.py")      # translate, build, load
    m.gcd(1071, 462)         # 21

`load` takes a `.py` file, a `.lean` file, or an already-built `.so`. The Lean package it builds
is `FFI/PastaFFI/`; see its README for what crosses the boundary and how.
"""

from .loader import Module, PastaLeanError, from_pylit, load, load_library, to_pylit

__all__ = ["load", "load_library", "Module", "PastaLeanError", "to_pylit", "from_pylit"]

# FFI — calling Lean from Python

- **`PastaFFI/`** — PastaLean's own, and installed by default: `uv pip install -e .` puts
  `pastalean.ffi` on the path. `load("calc.py")` translates, builds and loads, and the functions
  are then attributes. Values cross as `PyLit`, so tuples, dicts and `PyAny` carry, and both a
  Python raise and a Lean panic arrive as the right Python exception. Lean that PastaLean did not
  write crosses too, by naming the declarations. See its README.
- **`Nerodia/`** — the same direction through the Lean FRO's
  [Nerodia](https://github.com/leanprover/nerodia), which builds a real CPython extension module.
  Typed at the boundary, so it is tidier where the types are simple, but it cannot carry tuples,
  `Std.HashMap` or `PyAny`, and a Lean panic reaches Python as the default value with no exception.
  Needs Lean 4.37 and CPython 3.14, and is opt-in: nothing installs it.

Both are standalone: nothing in the root `lakefile.toml` requires either, so PastaLean builds with
no FFI toolchain present.

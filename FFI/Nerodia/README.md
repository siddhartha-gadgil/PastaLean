# Lean → Python through Nerodia

Publishes a PastaLean program as a native CPython extension module. Python imports the module and
calls the Lean through the C API; there is no serialisation step in between, and arguments and
results are ordinary Python objects. Nothing here proves anything — it is the running half of
PastaLean, reached from Python.

The other package, `FFI/PastaFFI`, does the same job through a hand-written C shim and a JSON
envelope, and ships with `pip install pastalean`. This one is built by hand, because
[Nerodia](https://github.com/leanprover/nerodia) needs a CPython that `pastalean` does not.

## Requirements

Lean 4.37, a C compiler, and CPython 3.14 or later built shared and not free-threaded. Point
`PYTHON3` at that interpreter if it is not the one named `python3` on your path; `nerodia_ffi`
sets it to whichever interpreter is running, since Nerodia compiles against the one that will load
the result.

`lean-toolchain` is pinned to the repository root's toolchain and `packagesDir` points at the
root's `.lake/packages`, so Mathlib is cloned and built once for the whole repository rather than
again for this package.

## Using it

```python
import nerodia_ffi

m = nerodia_ffi.load("demo/calc.py")
m.factorial(10)        # 3628800
m.list_max([])         # ValueError: empty
```

`load` takes `.py` programs, which it translates first, and `.lean` files, which it uses as they
are. A `.lean` file whose declarations carry no `'rn` suffix is not a translation, so its
declarations are published by name instead:

```python
m = nerodia_ffi.load("demo/calc.py", "demo/Plain.lean",
                     names=["Plain.sumSquares", "Plain.divisorsOf"])
```

`module=` names the Python module to build; the default is `pastaffi`. Note that CPython loads one
build of an extension per process, so every program you want has to be named in one `load` call.

Running `nerodia_ffi.py` as a script builds without importing, and prints the directory to put on
`sys.path` and the module name to import.

## What crosses

Arguments may be `int`, `bool`, `str`, `float`, `bytes`, a list of any of these, a dict, a tuple,
or `None`; results may be any of those as well. Lists arrive as any Python iterable and come back
as `list`. A Lean `α × β` becomes a tuple, which is how a function that mutates a parameter
returns both its result and the mutated value. Dictionaries and tuples are not in Nerodia's own
instance set; `PastaFFI/Bridge.lean` adds them.

A declaration whose type does not fit is skipped by the namespace sweep and is an error when named
explicitly, on the grounds that naming a declaration says you meant it:

```
#py_export_lean: Plain.applyTwice cannot cross the Python boundary.
        Its type is (ℕ → ℕ) → ℕ → ℕ; Nerodia must be able to marshal every argument and the result.
```

Nerodia rejects a dotted Python name, so when two programs want one name the first keeps it and
the second crosses under its Lean path with `_` for `.` — `Plain.gcd` becomes `Plain_gcd`. The
build reports the rename as a warning.

## How a failure crosses

A translated function that raises returns `PyExcept`, and the `PyException` inside it names a
Python class. `PastaFFI/Export.lean` looks that class up in `builtins` and raises it, so a Python
`raise ValueError("empty")` arrives in Python as a `ValueError`. A class `builtins` does not have
becomes a `RuntimeError` carrying the original name.

A Python runtime error inside pure Lean is a `pyPanic`, which returns `default` rather than
stopping and records its kind in `pyErrorLog`. The boundary forces the result inside a cleared log
and raises whatever the log then holds, so `xs[0]` on an empty list raises `IndexError` rather
than returning `0`. Note that only the kind is recorded, so the exception has no message, and that
the Lean runtime still writes a panic trace to stderr.

## The demos

```bash
python3 demo/run_demo.py      # calc.py and Plain.lean, every result checked against CPython
python3 demo/run_arrays.py    # arrays.py, which calls numpy through PastaLean's shims
```

`run_demo.py` covers the raising path, the panic path, a name both programs wanted, and the type
and arity errors. `run_arrays.py` compares against real numpy when it is installed.

## Building a wheel

`pyproject.toml` wires setuptools-lean to the `PastaFFI` module, so `uv build --wheel` produces an
installable `pastaffi` package for whatever `PastaFFI.lean` currently publishes.

## Layout

| Path | What it is |
| --- | --- |
| `PastaFFI/Bridge.lean` | The marshalling Nerodia does not supply, and raising a Python class by name |
| `PastaFFI/Export.lean` | `#py_export_rn` and `#py_export_lean`, and the adapters that put a result in `PyIO` |
| `PastaFFI.lean` | The module carrying `py_module`; `nerodia_ffi.load` overwrites it |
| `PastaFFI/Gen/` | Translated programs, written by `nerodia_ffi.load` |
| `nerodia_ffi.py` | Build and load from Python |
| `demo/` | The two demos and their sources |

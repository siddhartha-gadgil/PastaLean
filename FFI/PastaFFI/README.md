# PastaFFI — calling PastaLean's Lean from Python

PastaLean translates Python into Lean so it can be proved. This package runs the result: CPython
loads the generated Lean and calls it, with no Lean toolchain in the loop at call time.

Installing PastaLean installs it: `uv pip install -e .` puts `pastalean.ffi` on the path along
with the `pastalean` CLI. Nerodia, the other package under `FFI/`, stays opt-in.

```python
from pastalean import ffi as pl

m = pl.load("calc.py")        # translate, build, load
m.gcd(1071, 462)              # 21
m.drain([4, 5, 6])            # (15, [])  -- the result and the mutated parameter
m.list_max([])                # ValueError: empty
m.head_of([])                 # IndexError
```

`load` takes whichever you have:

| Argument | What happens |
|---|---|
| `calc.py` | Translated with PastaLean, built, loaded |
| `Calc.lean` | Built and loaded as is |
| `PastaFFI.pasta.so` | Loaded directly |

Several sources may be given and are published together, mixing kinds freely:

```python
m = pl.load("calc.py", "Plain.lean", names=["Plain.sumSquares"])
m.gcd(1071, 462)        # from the Python
m.sumSquares(5)         # from the Lean
```

Load everything you need in that one call. A shared object stays mapped for the life of a process,
so a second `load` of different sources cannot replace the Lean already there; it raises rather
than quietly calling the first program.

A build is skipped when nothing has changed, so a repeat load is immediate; pass `rebuild=True` to force one and `quiet=True` to
silence the progress lines. The first build links Mathlib and takes a few minutes; later ones take
about a second.

Nothing else is needed. No per-program Lean, no per-program Python, no build command.
`dir(m)` lists what the program defines, `m.gcd.__doc__` carries the docstring from the Python
source, and the wrong number of arguments is a `TypeError` before anything reaches Lean.

## When two programs want the same name

Nothing is shadowed. The first source listed keeps the short name, the other is registered under
its full Lean path, and loading warns so the choice is not silent:

```python
m = pl.load("calc.py", "Plain.lean", names=["Plain.gcd"])
# UserWarning: PastaLean.User.Root.gcd and Plain.gcd are both exported as 'gcd'.
#              'gcd' is PastaLean.User.Root.gcd; reach the other with m.call('Plain.gcd').

m.gcd(1071, 462)                  # calc.py's
m.call("Plain.gcd", 1071, 462)    # the other one
```

Every export is always reachable by its full path, collision or not, so
`m.call("PastaLean.User.Root.gcd", ...)` works too. `demo/Plain.lean` carries a `gcd` for exactly
this reason, and `run_demo.py` checks it.

## Lean that PastaLean did not write

A translated program needs nothing but its path, because its runnable declarations are found by
the `'rn` suffix they carry. Any other Lean works too, by naming the declarations to publish:

```python
m = pl.load("Plain.lean", names=["Plain.sumSquares", "Plain.divisorsOf"])
m.divisorsOf(12, [1, 2, 5, 6, 7, 12])     # (4, [1, 2, 6, 12])
```

The only requirement is that the types cross: every argument needs an `OfPyLit` instance and the
result a `ToPyLit` one. A named declaration that fails this is a build error that prints its type,
rather than being skipped. `demo/Plain.lean` is a worked example and includes such a declaration.

The package is standalone from the root one: nothing in the root `lakefile.toml` requires it, so
PastaLean builds with no FFI toolchain present.

## What `load` does

`PastaFFI/Generated.lean` is rewritten to import the program and name its namespaces:

```lean
import PastaFFI.Export
import PastaFFI.Gen.Calc

open PastaLean.FFI

#export_rn PastaLean.User.Root
```

`#export_rn` enumerates the runnable (`'rn`) declarations in those namespaces, synthesises a
marshalling instance for each, and registers the ones that have one; a declaration whose type
cannot cross is skipped rather than reported, because a generated module routinely holds
declarations never meant to cross. Lake then links the import closure into one shared object.

With `names=`, the last line is `#export_lean Plain.sumSquares ...` instead, which publishes the
declarations named whatever they are called.

That file is the only thing `load` edits, and it is tracked, so `git diff` shows which program the
built object holds. Writing it by hand and running `lake build +PastaFFI:sharedLib` is the same
thing done manually.

## How a value crosses

Arguments and results are carried as `PyLit`, the value type PastaLean already uses to mean the
same thing in CPython, in the runnable twin and in the provable twin. `Marshal.lean` adds
`OfPyLit`, the inbound direction, which did not exist before: the refutation search samples its
inputs inside Lean, so nothing had ever needed to decode one.

Going through `PyLit` rather than a typed C signature is what lets tuples, `Std.HashMap` and
`PyAny` cross. That matters because a PastaLean function that mutates a parameter returns it in a
tuple — `drain'rn : List ℤ → ℤ × List ℤ` — and a dict argument arrives as a `Std.HashMap`.

`Wrap.lean` turns a declaration of any arity into `List PyLit → BaseIO (Except String PyLit)` by
recursing on its arrow type, and covers the three result shapes a generated declaration has: a
pure value, `PyExcept α` for one that raises, and `IO α`.

## Errors

A raised Python exception crosses as a value and is re-raised on the Python side with its own
class, so `m.list_max([])` raises `ValueError`, not a wrapper type.

A `pyPanic` also raises, and this is the case worth knowing about. A compiled Lean panic does not
stop the program: it returns `default` and records the error kind in `pyErrorLog`. Left alone it
would hand Python a silently wrong `0`, so `runCall` clears the log, runs the call, and reads the
log back; a kind recorded during the call becomes the exception. Lean still prints its panic trace
to stderr, and the message is empty, because the kind is all `pyErrorLog` keeps.

## Layout

| | |
|---|---|
| `src/ffi/loader.py` | `load`, the `Module` dispatch, and the `PyLit` codec |
| `src/ffi/build.py` | Translate, write `Generated.lean`, link, build the shim |
| `shim.c` | The plain C ABI Python binds through, over Lean's `static inline` helpers |
| `PastaFFI/Marshal.lean` | `OfPyLit`, reading a Python value into Lean |
| `PastaFFI/Wrap.lean` | Applying a declaration of any arity to `PyLit` arguments |
| `PastaFFI/Export.lean` | `#export_rn` and `#export_lean`, the registry, and the `pasta_call` / `pasta_names` symbols |
| `lakefile.lean` | The `sharedLib` facet that links the import closure |

## Why a module facet rather than `lake build <lib>:shared`

The per-library facet fails with a build cycle, because the root package's libraries import each
other's modules: `PastaLean -> TypeInfer -> Libraries -> PastaLean`. Module imports stay acyclic,
so static linking never sees it, which is why `py2lean` builds. The `sharedLib` facet links
`linkInfoExport` — the flat object list for a module's whole import closure — in one step, so there
is no per-library stage to form a cycle. The result is about 230 MB, since the closure includes
Mathlib, and links in under a second.

## Tests

```bash
uv run python FFI/PastaFFI/test_codec.py        # the PyLit codec, no Lean needed
uv run python FFI/PastaFFI/demo/run_demo.py     # calc.py and Plain.lean together
uv run python FFI/PastaFFI/demo/run_arrays.py   # Arrays.lean, the numpy program
lake env lean RoundTrip.lean                    # ofLit . toLit = id on every supported shape
```

`demo/` holds three programs, each with its Lean beside it:

- `calc.py` and `Calc.lean` — plain Python, eight functions covering each shape that crosses:
  `int`, `str`, `list`, `dict`, one that raises, one that mutates its argument, and one that
  panics. `run_demo.py` loads this together with `Plain.lean`.
- `arrays.py` and `Arrays.lean` — the same, importing numpy, so library dispatch is covered as
  well. It uses `dot`, `mean`, `multiply`, `matmul`, `transpose`, `trace`, `eye` and `argmax`, and
  its results are checked against real numpy. `run_arrays.py` writes the expected values out, so it
  also runs with numpy absent.
- `Plain.lean` — ordinary Lean, with no Python source and no PastaLean in it.

The `.lean` files are what `pastalean translate` produces and are there to be read; loading the
`.py` regenerates one. Passing the `.lean` instead skips the translation step and is otherwise the
same, which is what `run_arrays.py` does. Regenerate them with:

```bash
uv run pastalean translate FFI/PastaFFI/demo/calc.py --target command > FFI/PastaFFI/demo/Calc.lean
```

Note that a numpy array does not itself cross: these functions take `list[float]` or
`list[list[float]]`, build the array inside, and return a scalar or a list. Note also that the
numpy members usable here are those the exact (ℚ) twin supports, since PastaLean translates both
twins; `np.max`, `np.sum`, `np.sort` and `np.std` return `Float` unconditionally and so cannot
appear in a `-> float` function.

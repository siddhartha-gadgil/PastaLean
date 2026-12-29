import VersoManual
import PastaLean
import Libraries
import Docs.Shared

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PastaLean
open Site
open Std.Do

set_option linter.unusedVariables false
set_option verso.code.warnLineLength 500

namespace Docs.Pages.Ffi.Pastaffi

#doc (Manual) "PastaFFI" =>
%%%
tag := "ffi-pastaffi"
%%%

`pastalean.ffi` loads a translated program into CPython and makes its functions attributes of a
module object. `uv pip install -e .` puts it on the path along with the `pastalean` console
script, so nothing else has to be built or configured first.

# Loading a program

```python
from pastalean import ffi as pl

m = pl.load("calc.py")        # translate, build, load
m.gcd(1071, 462)              # 21
m.drain([4, 5, 6])            # (15, [])  -- the result and the mutated parameter
m.list_max([])                # ValueError: empty
m.head_of([])                 # IndexError
```

`load` accepts a `.py` file, which is translated with PastaLean and then built; a `.lean` file,
which is built as it stands; or an already-built `.so`, which is loaded directly. `rebuild=True`
forces a build and `quiet=True` silences the progress lines. A build is skipped when nothing has changed, so a repeat load is immediate.
The first build links Mathlib and takes a few minutes; later ones take about a second.

Nothing else is needed: no per-program Lean, no per-program Python, no build command. `dir(m)`
lists the exported names, `m.gcd.__doc__` carries the docstring from the Python source, and the
wrong number of arguments raises `TypeError` before anything reaches Lean.

Several sources may be given and are published together, mixing kinds freely:

```python
m = pl.load("calc.py", "Plain.lean", names=["Plain.sumSquares"])
m.gcd(1071, 462)        # from the Python
m.sumSquares(5)         # from the Lean
```

Load everything needed in that one call. A shared object stays mapped for the life of a process,
so a second `load` of different sources cannot replace the Lean already there; it raises
rather than quietly calling the first program.

# When two programs want the same name

Nothing is shadowed. The first source listed keeps the short name, the other is registered under
its full Lean path, and loading warns so the choice is not silent.

```python
m = pl.load("calc.py", "Plain.lean", names=["Plain.gcd"])
# UserWarning: PastaLean.User.Root.gcd and Plain.gcd are both exported as 'gcd'.
#              'gcd' is PastaLean.User.Root.gcd; reach the other with m.call('Plain.gcd').

m.gcd(1071, 462)                  # calc.py's
m.call("Plain.gcd", 1071, 462)    # the other one
```

Note that every export is reachable by its full path whether or not it collided, so
`m.call("PastaLean.User.Root.gcd", ...)` works as well.

# Lean that PastaLean did not write

A translated program needs nothing but its path, because its runnable declarations are found by
the `'rn` suffix they carry. Any other Lean crosses as well, by naming the declarations to
publish.

```python
m = pl.load("Plain.lean", names=["Plain.sumSquares", "Plain.divisorsOf"])
m.divisorsOf(12, [1, 2, 5, 6, 7, 12])     # (4, [1, 2, 6, 12])
```

The requirement is that the types cross: every argument type needs an `OfPyLit` instance and the
result a `ToPyLit` one. A named declaration that fails it is a build error printing its type. Note
that the sweep over a translated module skips such a declaration silently instead, because a
generated module routinely holds declarations never meant to cross.

# What `load` builds

`load` rewrites one Lean file, `FFI/PastaFFI/PastaFFI/Generated.lean`:

```leanRaw
import PastaFFI.Export
import PastaFFI.Gen.Calc

open PastaLean.FFI

#export_rn PastaLean.User.Root
```

`#export_rn` is a command elaborator. It enumerates the runnable (`'rn`) declarations in the named
namespaces, synthesises a marshalling instance for each, and registers the ones that have one.
`#export_lean` followed by names is the general form, used for plain Lean. Lake then links the
whole import closure into one shared object, about 230 MB, since the closure includes Mathlib.

That file is the only one `load` edits, so which program the built object holds can be read off
it. Writing it by hand and running `lake build +PastaFFI:sharedLib` does the same work.

# How a value crosses

Arguments and results are carried as `PyLit`, the value type PastaLean already uses to mean the
same thing in CPython, in the runnable twin and in the provable twin; it is defined in
`PastaLean/PyVerify/Refute/PyLit.lean`. `ToPyLit` already existed for the outbound direction. The
FFI adds `OfPyLit` for the inbound one, which did not exist because the refutation search samples
its inputs inside Lean and never had to decode one.

Going through `PyLit` is what lets tuples, `Std.HashMap` and `PyAny` cross, which matters because
a PastaLean function that mutates a parameter returns it in a tuple,
`drain'rn : List ℤ → ℤ × List ℤ`, and a dict argument arrives as a `Std.HashMap`.

`PastaFFI/Wrap.lean` turns a declaration of any arity into
`List PyLit → BaseIO (Except String PyLit)` by recursing on its arrow type. It covers the result
shapes a generated declaration has: a pure value, `PyExcept α` for one that raises, and `IO α`.

# Errors

A raised Python exception crosses as a value and is re-raised on the Python side with its own
class, so `m.list_max([])` raises `ValueError`.

A `pyPanic` also raises, and that case is the one worth explaining. A compiled Lean panic does not
stop the program: it returns `default` and records the error kind in `pyErrorLog`. Left alone it
would hand Python a silently wrong `0`, so the FFI clears the log, runs the call, and reads the
log back; a kind recorded during the call becomes the exception. Note that Lean still prints its
panic trace to stderr, and that the message is empty, because the kind is all `pyErrorLog` keeps.

# Library imports

A program that imports a library crosses like any other. `demo/arrays.py` calls numpy, and its
results match real numpy exactly.

```python
def gram_corner(a: list[list[float]]) -> float:
    gram = np.matmul(a, np.transpose(a))
    return gram[0][0]
```

Note that a numpy array does not itself cross: these functions take `list[float]` or
`list[list[float]]`, build the array inside, and return a scalar or a list. The numpy members
usable here are those the exact (ℚ) twin supports, since PastaLean translates both twins;
`np.max`, `np.sum`, `np.sort` and `np.std` return `Float` unconditionally and so cannot appear in
a `-> float` function.

# The demos

`FFI/PastaFFI/demo/` holds the worked examples, each with the script that exercises it.

```bash
uv run python FFI/PastaFFI/demo/run_demo.py     # calc.py and Plain.lean together
uv run python FFI/PastaFFI/demo/run_arrays.py   # Arrays.lean, the numpy program
```

`calc.py` is plain Python covering each shape that crosses: `int`, `str`, `list`, `dict`, a
function that raises, one that mutates its argument, and one that panics. `arrays.py` is the same
with numpy imported, and `run_arrays.py` writes the expected values out, so it also runs with
numpy absent. `Plain.lean` is ordinary Lean published by name, and it includes a declaration that
is correctly refused.

Each Python program has its translation beside it, `Calc.lean` and `Arrays.lean`, so the generated
Lean can be read without running anything. Loading the `.py` regenerates one; passing the `.lean`
instead skips the translation step and is otherwise the same, which is what `run_arrays.py` does.

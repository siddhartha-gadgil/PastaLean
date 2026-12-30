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

PastaLean provides an inbuilt *PastaFFI* for calling Lean code directly from Python. It is installed with the `pastalean` script.
You can load it with `pastalean.ffi` loads PastaLean code into CPython. It returns a module-like object whose attributes are the exported functions.

# A translated program

PastaLean turns a Python file into Lean. Each function becomes two declarations: one for proving,
and a runnable twin carrying the `'rn` suffix. The FFI publishes only the runnable twin, since FFI is meant to be computable and provable twin may be non-computable often.

```sourcePython
FFI/PastaFFI/demo/calc.py
```

```sourceLean
FFI/PastaFFI/demo/Calc.lean
```

Consider the example `demo/calc.py` as above. It is plain Python covering each shape
that crosses: `int`, `str`, `list`, `dict`, a function that raises, one that mutates its argument,
and one that panics. `drain` is the interesting case, because it writes to its parameter:

```python
def drain(xs: list[int]) -> int:
    total = 0
    while len(xs) > 0:
        total = total + xs[len(xs) - 1]
        xs.pop()
    return total
```

PastaLean translates this file(including the `drain` function) in `demo/Calc.lean`. Lean values do not change in place, so the loop rebuilds `xs` and
the function returns both the total and the list it was left with:

```leanRaw
namespace PastaLean.User.Root

def drain'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      let mut total : Int := (0 : Int)
      while (PastaLean.pyLen xs > (0 : Int)) do
        total := total +ₚ xs⦋PastaLean.pyLen xs -ₚ (1 : Int)⦌
        xs := PastaLean.pyPopRest xs
      let p'_ret_1 := (total, xs)
      return p'_ret_1)
```

Both files are below: the Python as it is written, and the whole translation as PastaLean emits it.

# Loading a program

```python
from pastalean import ffi as pl

m = pl.load("calc.py")        # translate, build, load
m.gcd(1071, 462)              # 21
m.drain([4, 5, 6])            # (15, [])  -- the result and the mutated parameter
m.list_max([])                # ValueError: empty
m.head_of([])                 # IndexError
```

`load` accepts three kinds of input:

* A `.py` file is translated and built.
* A `.lean` file is built without translation.
* A `.so` file is loaded directly.

Use `rebuild=True` to force a build. Use `quiet=True` to hide progress messages. Unchanged inputs are not rebuilt.

You do not need a separate Lean file, Python wrapper, or build command. `dir(m)` lists the
exported names. Python docstrings are available through `m.gcd.__doc__`. Python checks the
number of arguments before calling Lean.

Several sources can be loaded and published together:

```python
m = pl.load("calc.py", "Plain.lean", names=["Plain.sumSquares"])
m.gcd(1071, 462)        # from the Python
m.sumSquares(5)         # from the Lean
```

Load all the sources needed by a program in one call. The shared object remains loaded for the
life of the process. A later call with different sources raises an error instead of replacing
the loaded Lean code.

# The `pastalean.ffi` API

`from pastalean import ffi` exports `load`, `load_library`, `Module`, `PastaLeanError`,
`to_pylit` and `from_pylit`.

```python
load(source, *more, names=None, rebuild=False, quiet=False, shim_path=None) -> Module
```

Translates, builds and opens one or more sources, and returns the module they are reached
through.

* `source`, `*more` — the sources to publish. A `.py` file is translated and built, a `.lean` file
  is built as it stands, and a `.so` file is opened directly. A `.so` is given on its own; listing
  one beside a source file raises `RuntimeError`.
* `names` — Lean declarations to publish by full path, for Lean that carries no `'rn` suffix.
  Defaults to `None`, which publishes only what the namespace sweep finds.
* `rebuild` — build even when the sources are unchanged. Defaults to `False`.
* `quiet` — suppress the progress lines. Defaults to `False`.
* `shim_path` — the `libpastashim.so` to open. Defaults to `None`, which looks in `FFI/` and
  beside the shared object.

Raises `RuntimeError` when the process has already opened a different build of the same shared
object, because a mapped object cannot be replaced.

```python
load_library(so_path, shim_path=None) -> Module
```

Opens an already-built shared object without looking at any source. `load` calls it once the
build is done. Raises `RuntimeError` if the file does not exist or the Lean runtime fails to
initialise.

`Module` is what `load` returns, one instance per shared object. Its attributes are the exported
Lean functions.

* `m.<name>` — the export called `name`, as a Python function. It is built on first access and
  cached. An unexported name raises `AttributeError`.
* `m.call(name, *args)` — call an export by name. This is the only way to reach one whose name is
  not a Python identifier, such as `"Plain.gcd"` after a collision, and every export can also be
  reached by its full Lean path.
* `dir(m)` — the exported names, together with `call`.
* `repr(m)` — the shared object's filename and how many declarations it exports.

Each bound function carries the arity, name and docstring of the Lean declaration behind it.

* `fn.__name__`, `fn.__qualname__` — the exported name.
* `fn.__doc__` — the declaration's docstring, or `Lean declaration <full Lean path>.` when it has
  none.
* Calling with the wrong number of arguments raises `TypeError` before anything reaches Lean.

Loading two sources that export one short name emits a `UserWarning`. The first source listed
keeps the short name and the other is registered under its full Lean path, so nothing is
shadowed.

A module built from `calc.py` and `Plain.lean` together looks like this:

```python
m = pl.load("calc.py", "Plain.lean",
            names=["Plain.sumSquares", "Plain.divisorsOf", "Plain.gcd"])
```

```text
>>> m
<pastalean.ffi.Module PastaFFI.pasta.so: 11 export(s)>
>>> dir(m)
['Plain.gcd', 'call', 'count_vowels', 'divisorsOf', 'drain', 'factorial', 'gcd', 'head_of',
 'list_max', 'running_total', 'sumSquares', 'tally']
>>> m.sumSquares.__doc__
'The sum of the first `n` squares.'
>>> m.gcd.__doc__
'Lean declaration PastaLean.User.Root.gcd.'
>>> m.gcd(1071, 462, 7)
TypeError: gcd() takes 2 argument(s), got 3
>>> m.call("Plain.gcd", 1071, 462)
21
```

Eight of those names come from `calc.py` and three from `Plain.lean`. A name is the last component
of its Lean path, except where two sources collided, which is why `Plain.gcd` is listed in full.

`PastaLeanError` is a subclass of `RuntimeError`, raised when the Lean side reports a failed call
or returns a value Python cannot represent. An exception the Lean program itself raised arrives as its own class
instead, so `m.list_max([])` raises `ValueError` rather than this.

`to_pylit` and `from_pylit` are the codec the boundary uses, exported for callers that need to
encode or decode a value themselves.

```python
to_pylit(obj) -> dict      # one key, named for the PyLit tag
from_pylit(j) -> object
```

`to_pylit` accepts `bool`, `int`, `str`, `None`, `float`, `Fraction`, `list`, `tuple`, `set`,
`frozenset`, `dict`, any `BaseException`, and a `SimpleNamespace` standing for a class instance.
Anything else raises `TypeError`.

`from_pylit` returns the matching Python value. Note that a Lean `ℚ` decodes to `float` rather
than to `Fraction`, an `exc` decodes to an exception instance that the call layer then raises,
and a Lean function decodes to a Python callable backed by the table of values Lean recorded for
it.


# Lean that PastaLean did not write

PastaLean searches its namespaces for declarations with the `'rn` suffix. These are the runnable versions generated by the translator.

Hand-written Lean may not have the `'rn` suffix. For that code, list the declarations to export with `names` from within Python, no changes needed in the Lean source.

```sourceLean
FFI/PastaFFI/demo/Plain.lean
```

`demo/Plain.lean` is ordinary Lean. `names` lists the ones to publish, by full Lean path. Each arrives on the module under its last
component, and a `Nat × List Nat` result arrives as a Python tuple:

```python
from pastalean import ffi as pl

m = pl.load("Plain.lean", names=["Plain.sumSquares", "Plain.divisorsOf"])
m.sumSquares(5)                           # 55
m.divisorsOf(12, [1, 2, 5, 6, 7, 12])     # (4, [1, 2, 6, 12])
```

The argument and result types must be transferable between Python and Lean. Each argument needs
an `OfPyLit` instance, and the result needs a `ToPyLit` instance. If a named declaration does
not meet this requirement, the build prints its type and fails.

The example `Plain.applyTwice` cannot be exported because it takes a Lean function as an
argument. A translated module treats this case differently: its namespace may contain many
internal declarations, so declarations without a suitable transfer type are skipped.

# Marshalling a type of your own

The two classes a declaration needs are `PastaLean.Refute.ToPyLit`, defined in
`PastaLean/PyVerify/Refute/PyLit.lean` and already used by the refutation search, and
`PastaLean.FFI.OfPyLit`, defined in `FFI/PastaFFI/PastaFFI/Marshal.lean` and added for the FFI.
`import PastaFFI.Export` brings both in, together with the rest of PastaLean.

```leanRaw
class ToPyLit (α : Type) where
  toLit : α → PyLit

class OfPyLit (α : Type) where
  ofLit : PyLit → Except String α
```

Both are provided for `Int`, `Nat`, `Bool`, `Unit`, `String`, `Float`, `Rat`, `List α`, `Array α`,
`Option α`, `α × β`, `PySet α`, `Std.HashMap κ ν` and `PyAny`. Each instance mirrors the other, so
a value that makes the round trip comes back unchanged.

A type PastaLean never produces needs the pair written out. `demo/Marshal.lean` does that for a
structure, which crosses as a Python 2-tuple:

```leanRaw
structure Point where
  x : Int
  y : Int

instance : ToPyLit Point where
  toLit p := .tuple [.int p.x, .int p.y]

instance : OfPyLit Point where
  ofLit
    | .tuple [a, b] => return ⟨← ofLit a, ← ofLit b⟩
    | l => throw s!"expected a point as a 2-tuple, got {(PyLit.toJson l).compress}"
```

`toLit` says what the Python value looks like and `ofLit` reads that shape back. Write them as
inverses: a value that goes out and comes in again should be the one you started with.

Instances compose, so nothing further is needed for `List Point` or for a pair holding one. The
declarations below take and return points without mentioning the encoding again:

```python
m = pl.load("Marshal.lean",
            names=["Marshal.midpoint", "Marshal.inBox", "Marshal.spread"])
```

```text
>>> m.midpoint((1, 2), (5, 8))
(3, 5)
>>> m.inBox(3, [(1, 2), (5, 0), (-3, 3)])
[(1, 2), (-3, 3)]
>>> m.spread([(1, 1), (2, 3)])
(2, [(2, 3)])
```

`ofLit` returns `Except String α`, and its message is what the caller sees. A value of the wrong
shape is refused at the boundary, before any Lean runs on it:

```text
>>> m.midpoint((1, 2, 3), (5, 8))
PastaLeanError: argument 0: expected a point as a 2-tuple, got {"tuple":[{"int":1},{"int":2},{"int":3}]}
```

```sourceLean
FFI/PastaFFI/demo/Marshal.lean
```

Several things have no instance and no sensible one to write. A declaration that mentions one in
an argument is refused by `#export_lean` and skipped by the namespace sweep.

* A Lean function as an argument. `ToPyLit (PyFn α β)` exists, so a function can come back as a
  result, but nothing reads a Python callable into Lean. This is why `Plain.applyTwice`, of type
  `(Nat → Nat) → Nat → Nat`, cannot cross.
* `PastaLean.Ref`, the container type heap mode uses, which is why a program translated with
  `--heap` publishes only the functions that take no container.
* `Float32`, `ByteArray`, `Fin n` and `Vector`, which the Python side has no counterpart for.
* Any structure or inductive of your own, until you write the two instances as above.


# What `load` builds

`load` writes one generated Lean file, `FFI/PastaFFI/PastaFFI/Generated.lean`:

```leanRaw
import PastaFFI.Export
import PastaFFI.Gen.Calc

open PastaLean.FFI

#export_rn PastaLean.User.Root
```

`#export_rn` finds runnable declarations in the named namespaces and exports the ones whose types
can cross the boundary. `#export_lean` exports named hand-written declarations. Lake then links
the imports into one shared object.

That generated file is the only file that `load` edits. It therefore shows exactly which program
is in the shared object. You can write it yourself and run
`lake build +PastaFFI:sharedLib` to perform the same build.

`PastaFFI.Gen.Calc` is the translation of `calc.py`. Passing `demo/Calc.lean` to `load` instead of
the Python skips the translation step and is otherwise the same.

# When two programs want the same name

Names are never silently shadowed. One export keeps the short name. The other is also exported,
but only under its full Lean name. `load` emits a warning about the collision.

```python
m = pl.load("calc.py", "Plain.lean", names=["Plain.gcd"])
# UserWarning: PastaLean.User.Root.gcd and Plain.gcd are both exported as 'gcd'.
#              'gcd' is PastaLean.User.Root.gcd; reach the other with m.call('Plain.gcd')
#              or getattr(m, 'Plain.gcd').

m.gcd(1071, 462)                    # calc.py's
m.call("Plain.gcd", 1071, 462)      # the other one
getattr(m, "Plain.gcd")(1071, 462)  # the same function
```

Every export can be called by its full Lean path, even when there is no collision.

Which one keeps the short name follows the generated file rather than the argument list. The
namespace sweeps are emitted before the named declarations, so a translated program always wins
over Lean published by name, whichever order the sources were given in. Between two translated
programs the order of the sources decides, and between two named declarations the order within
`names`.

The full Lean path is what tells two exports apart, so a declaration in no namespace has nothing
to fall back on. It carries Lean's own spelling for the root instead:

```python
m = pl.load("calc.py", "RootLevel.lean", names=["factorial"])
# UserWarning: PastaLean.User.Root.factorial and _root_.factorial are both exported as
#              'factorial'. 'factorial' is PastaLean.User.Root.factorial; reach the other
#              with m.call('_root_.factorial') or getattr(m, '_root_.factorial').

m.factorial(5)                  # calc.py's
m.call("_root_.factorial", 5)   # the one at the root
```

# How a value crosses

## Python values and Lean values

The boundary uses `PyLit`, PastaLean's common representation for Python-shaped values. Python
arguments are decoded with `OfPyLit`. Lean results are encoded with `ToPyLit`.

This boundary is a conversion, not shared Python object state. Python passes a list or dictionary
as an object reference, but Lean receives a value. Lean code does not mutate the Python object in
place. A function that changes a parameter returns the changed value, usually together with its
ordinary result. For example, `drain'rn` has type
`List ℤ → ℤ × List ℤ`; Python sees the result and the new list as a tuple.

The same rule applies to dictionaries. A Python dictionary is decoded as a `Std.HashMap`, and
the result is encoded back to a Python dictionary. Tuples, `Std.HashMap`, and `PyAny` can cross
because they have `PyLit` conversions.

`PastaFFI/Wrap.lean` turns a function of any arity into a wrapper that accepts a list of `PyLit`
values and returns either a `PyLit` value or an error. It supports pure results, `PyExcept α`
for functions that raise, and `IO α` for effectful functions.

# Errors

A Python exception is represented as a value while it crosses Lean. The Python wrapper turns it
back into the original exception class, so `m.list_max([])` raises `ValueError`.

A `pyPanic` is handled separately. Compiled Lean records the panic and returns a default value.
The FFI clears `pyErrorLog` before the call and checks it afterwards. If the call recorded a
panic, Python raises an exception instead of receiving the default value. Lean still prints its
panic trace to stderr. The exception message is empty because `pyErrorLog` stores only the kind.

# Library imports

A program can import a library in the usual way. For example, `demo/arrays.py` calls numpy.
Only the function's arguments and result cross the FFI boundary; the numpy array itself does not.

```python
def gram_corner(a: list[list[float]]) -> float:
    gram = np.matmul(a, np.transpose(a))
    return gram[0][0]
```

These functions take `list[float]` or `list[list[float]]`, build the numpy array inside the
function, and return a scalar or a list. The translated and exact twins must agree on the types.
For example, `np.max`, `np.sum`, `np.sort`, and `np.std` return `Float` unconditionally, so they
cannot be used in a function whose result is declared as `float`.

```sourcePython
FFI/PastaFFI/demo/arrays.py
```

```sourceLean
FFI/PastaFFI/demo/Arrays.lean
```

# The demos

`FFI/PastaFFI/demo/` contains the examples and their test scripts. The scripts compare the
results with CPython.

```bash
uv run python FFI/PastaFFI/demo/run_demo.py          # calc.py and Plain.lean together
uv run python FFI/PastaFFI/demo/run_arrays.py        # Arrays.lean, the numpy program
uv run python FFI/PastaFFI/demo/run_marshal.py       # Marshal.lean, the hand-written instances
uv run python FFI/PastaFFI/demo/run_differential.py  # cases.py, every call against CPython
```

`run_arrays.py` writes the expected values out rather than importing numpy, so it also runs with
numpy absent, and it loads `Arrays.lean` rather than `arrays.py`.

`run_differential.py` is the broad one. `cases.py` holds thirty-odd ordinary Python functions over
integers, strings, lists, dicts, sets, tuples and floats, including the ones that raise, the ones
that panic and the ones that write to a parameter. Every call is made twice on the same inputs,
once against the imported Python and once against the Lean, and the two are compared; a function
that writes to a parameter is compared as a pair, the return value and the parameter as it stands
afterwards. The run ends with the aliasing cases, which assert the documented difference rather
than agreement, so a change in either direction fails.

```text
1273 checks, 0 failure(s): PASSED
```

Two things the run reports rather than fails on. Fifty-eight exceptions crossed with their class
but no message, which is the panic path described under [Errors](REL/ffi/pastaffi/#errors); an
explicit `raise` keeps its message and those were compared in full. And one known divergence that
is the translation rather than the FFI: `str.upper()` is ASCII only, because Lean's
`Char.toUpper` is, so `upper_first("αβγ")` gives `"Αβγ"` under CPython and `"αβγ"` here. That case
is listed in the script and fails if the two ever agree, so the note goes away with the fix.

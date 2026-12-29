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

namespace Docs.Pages.Ffi.Nerodia

#doc (Manual) "Nerodia" =>
%%%
tag := "ffi-nerodia"
%%%

[Nerodia](https://github.com/leanprover/nerodia) is the Lean FRO's Lean-to-Python FFI, released
under Apache 2.0. It compiles Lean into a CPython extension module, so `import pastaffi` behaves
like any other import and the result can be packaged as a wheel that runs without a Lean
toolchain.

`FFI/Nerodia/` is PastaLean's package on top of it. It publishes a translated program the same way
`FFI/PastaFFI/` does, and the two agree on what a program returns.

# What you need

CPython 3.14 or later, built shared and not free-threaded. Plus Lean 4.37 or later and a C
compiler.

Nothing installs this package. Build it from its own directory:

```bash
cd FFI/Nerodia
python3 demo/run_demo.py
```

The first build links Mathlib and takes a few minutes. Later ones take about a second, because the
package shares the repository root's toolchain and its `.lake/packages`, so Mathlib is built once
for the whole repository.

# Loading a program

```python
import nerodia_ffi

m = nerodia_ffi.load("demo/calc.py")
m.factorial(10)        # 3628800
m.gcd(1071, 462)       # 21
m.drain([4, 5, 6])     # (15, []) -- the result and the mutated parameter
```

`load` takes `.py` files, which it translates first, and `.lean` files, which it uses as they are.
Declarations from a translated program are found by the `'rn` suffix they carry. Lean that
PastaLean did not write has no such suffix, so you name what you want:

```python
m = nerodia_ffi.load("demo/calc.py", "demo/Plain.lean",
                     names=["Plain.sumSquares", "Plain.divisorsOf"])
```

`module=` sets the Python module name; the default is `pastaffi`. Note that CPython keeps one
build of a module for the life of a process, so name everything you want in one `load`.

# Errors

A wrong argument is caught before any Lean runs:

```python
>>> m.factorial('x')
TypeError: pastaffi.factorial() argument 1 must be int, got str
```

A Python `raise` in the source arrives in Python as the same class. The translated function
returns {name}`PastaLean.PyExcept`, the {name}`PastaLean.PyException` inside it names a class, and
the boundary looks that class up in `builtins` and raises it. A class `builtins` does not have
becomes a `RuntimeError` carrying the original name.

```python
>>> m.list_max([])
ValueError: empty
```

An error from inside pure Lean also arrives as an exception. That takes a little more work.
{name}`PastaLean.pyPanic` does not stop the program: it returns `default` and writes its error
kind to {name}`PastaLean.pyErrorLog`. Lean is strict, so by the time the boundary saw such a
result the kind would already be in the log, with nothing to say whether this call put it there.
The adapters take the result unevaluated and force it inside a cleared log instead.

```python
>>> m.head_of([])
IndexError
```

Note that the log holds only the kind, so the exception has no message, and that the Lean runtime
still prints a panic trace to stderr first.

# What can cross

Nerodia reads the Lean type and works out the Python signature from it. It handles `Nat`, `Int`,
the fixed-width integer types, `Fin n`, `Bool`, `String`, `Float`, `Float32`, `ByteArray`, `List`,
`Array`, `Vector`, `Option`, and its own `Py T`, `PyObject` and `PyAny`. `IO α`, `BaseIO α`,
`PyIO α` and `PyBaseIO α` work as results, though not as arguments.

`PastaFFI/Bridge.lean` adds the two kinds a translated program needs. `α × β` becomes a tuple,
which is how a function that mutates a parameter hands back both the result and the new value.
`Std.HashMap α β` becomes a dict.

Anything else is skipped by the namespace sweep. Naming it explicitly is an error:

```
#py_export_lean: Plain.applyTwice cannot cross the Python boundary.
        Its type is (ℕ → ℕ) → ℕ → ℕ; Nerodia must be able to marshal every argument and the result.
```

# How the wrappers are written

`py_module` names the module and `@[py_module_fn]` marks a definition to export. The attribute
takes the Python name, so a camel-case Lean definition can export as snake case, and the Lean
docstring becomes the Python `__doc__`.

Note that `@[py_module_fn]` is refused on an imported declaration. A translated program therefore
cannot be imported and tagged; each export needs a wrapper in the file that carries `py_module`.
Two commands write those wrappers. `#py_export_rn` sweeps the runnable declarations under a
namespace and emits one definition per declaration that can cross. `#py_export_lean` does the same
for declarations you name. The file `nerodia_ffi.load` writes is:

```leanRaw
import PastaFFI.Export
import PastaFFI.Gen.Calc
import PastaFFI.Gen.Plain

open scoped Nerodia
open PastaFFI

py_module "pastaffi"

#py_export_rn PastaLean.User.Root
#py_export_lean Plain.sumSquares Plain.spell Plain.divisorsOf Plain.gcd
```

Nerodia rejects a dotted Python name. So when two programs want one name, the first keeps it and
the second crosses under its Lean path with `_` for `.`, turning `Plain.gcd` into `Plain_gcd`. The
build reports the rename as a warning.

# Choosing between the two packages

Both publish the same programs and return the same results. Nerodia calls Lean directly through
the C API, its errors are Python exceptions raised by the interpreter, and what it builds is an
importable module you can ship as a wheel. PastaFFI comes with `pip install pastalean` and runs on
any CPython, while Nerodia needs CPython 3.14 and a build by hand.

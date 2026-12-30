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

[Nerodia](https://github.com/leanprover/nerodia) is the leanprover community's Lean-to-Python FFI,
released under Apache 2.0 and modelled on PyO3. It lets you write a native CPython extension module
in pure Lean: you name the module, mark the definitions to export, and Nerodia reads their Lean
types to work out the Python signatures and the conversions each way. Lake drives the whole build,
so there is no C to write and no binding layer to keep in step with the Lean. The extension it
builds holds the compiled Lean, so Python imports it like any other module, and a wheel of it
installs on a machine with no Lean toolchain.

Note that Nerodia describes itself as a work in progress with a limited API, released for feedback
on its design and build process.

`FFI/Nerodia/` is PastaLean's package on top of it. It publishes the same programs `FFI/PastaFFI/`
does, and the next section is what separates the two.

# Installing it

Nerodia is a Lake dependency, not something `pip` installs. `FFI/Nerodia/lakefile.toml` requires
it by name and `lake-manifest.json` pins the revision, so a build fetches it into the repository
root's `.lake/packages` with nothing to install by hand.

```toml
[[require]]
name = "nerodia"
scope = "leanprover"
rev = "release/lean-v4.37"
```

What you do have to provide is CPython 3.14 or later, built shared and not free-threaded, plus
Lean 4.37 or later and a C compiler. Nerodia compiles against the interpreter that will load the
result, so `nerodia_ffi` points `PYTHON3` at whichever interpreter is running.

`nerodia_ffi.py` is one module in `FFI/Nerodia/` and is not installed either, so everything runs
from that directory:

```bash
cd FFI/Nerodia
uv run --python 3.14 python demo/run_demo.py
```

The first build links Mathlib and takes a few minutes; later ones take about a second, because the
package shares the root's toolchain and `.lake/packages`. Note that `lake update` here rewrites
`lean-toolchain` to Nerodia's own `v4.37.1`, which has to be put back.

# How it differs from PastaFFI

Both packages publish the same programs and return the same values.

PastaFFI ships with `pip install pastalean` and runs on any CPython. Its boundary goes through
`PyLit`, so it carries any type that has a `ToPyLit` and an `OfPyLit` instance, including `PyAny`,
`Rat` and `PySet`. It also keeps the Lean path of a name two programs both want, where Nerodia has
to flatten it:

```python
m.call("Plain.gcd", 1071, 462)     # PastaFFI
m.Plain_gcd(1071, 462)             # here
```

Nerodia is better in the places below. The first three come with any `load`, which is the one
command that builds the extension:

```bash
cd FFI/Nerodia
uv run --python 3.14 python -c "import nerodia_ffi; nerodia_ffi.load('demo/calc.py')"
```

Errors come from the interpreter, before any Lean runs, so they read like any other module's:

```python
>>> m.factorial("x")
PastaLeanError: argument 0: expected an int, got {"str":"x"}      # PastaFFI
TypeError: pastaffi.factorial() argument 1 must be int, got str   # here
```

That build also writes a type stub from the Lean types, at
`.lake/build/ext/pastaffi/__init__.pyi` beside the module, so an editor can complete and check a
call:

```python
def gcd(_1: int, _2: int, /) -> int: ...
def drain(_: Iterable[int], /) -> tuple: ...
```

PastaFFI resolves names through `__getattr__`, so there is nothing to complete against.

A call is a C call. PastaFFI reaches the Lean through two C symbols, encoding the arguments and
the result as JSON each time:

```
pasta_call("gcd", '[{"int":1071},{"int":462}]')  ->  '{"ok":true,"value":{"int":21}}'
```

Note that skipping that encoding is a structural difference and has not been measured.

Finally, `uv build --wheel` in `FFI/Nerodia` packages whatever `PastaFFI.lean` currently
publishes, writing `dist/pasta_ffi-0.1.0-cp314-abi3-linux_x86_64.whl`. Someone else installs and
imports that with no Lean toolchain present, where PastaFFI needs the repository.

# How Nerodia binds Lean to CPython

Nerodia's build has a step Lake does not normally have. `nerodiac`, a Lean executable in the
package, loads the elaborated module, finds the definitions carrying `@[py_module_fn]`, and writes
two files from their Lean types: a C file and a type stub. The C file is a CPython module
definition, one entry per export:

```text
static PyMethodDef module_methods[] = {
  { .ml_name = "gcd", .ml_flags = METH_FASTCALL, ... },
  ...
};

PyMODINIT_FUNC PyInit__lean(void) {
  return PyModuleDef_Init(&module);
}
```

It is compiled with `Py_LIMITED_API` defined, so the extension is `abi3` and one build serves
later CPython versions, and then linked with the Lean import closure into a single shared object.
That object is what Python imports: `PyInit__lean` is the entry point CPython calls, each export
is an ordinary `METH_FASTCALL` C function, and a call goes straight into compiled Lean with no
layer in between.

PastaFFI reaches the same place by hand. It has no code generator. Two Lean functions are tagged
`@[export pasta_call]` and `@[export pasta_names]`, a small `shim.c` wraps them in a plain C ABI
because the `lean_*` helpers are `static inline` and have no symbol for `ctypes` to bind to, and
`ctypes` calls that shim with the arguments and the result encoded as JSON on every call.

# How PastaLean binds to Nerodia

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

`demo/Plain.lean` is the Lean those two commands publish. Note that it declares no module and
carries no attribute of its own; the wrappers are written for it elsewhere.

```sourceLean
FFI/Nerodia/demo/Plain.lean
```

Two further pieces sit between a translated program and Nerodia. `PastaFFI/Bridge.lean` supplies
the marshalling Nerodia does not have, `α × β` as a tuple and `Std.HashMap α β` as a dict, and
raises a Python class by name by looking it up in `builtins`. `PastaFFI/Export.lean` wraps each
declaration in the adapter its result shape needs, so a plain value, a `PyExcept` and an `IO` all
arrive at Nerodia as `PyIO`. That is what lets a Python `raise` and a Lean panic both come out as
Python exceptions, which the next sections cover.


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

`FFI/Nerodia/demo/` holds `calc.py` and `arrays.py`, which are copies of the PastaFFI ones and are
shown on [PastaFFI](REL/ffi/pastaffi/). `Plain.lean` is its own, and appears below.

# The `nerodia_ffi` API

`nerodia_ffi` is a single module in `FFI/Nerodia/`. It is not installed, so it is imported from
that directory.

## `load`

```python
load(*sources, module="pastaffi", names=None, quiet=False) -> ModuleType
```

Builds the extension for `sources`, puts it on `sys.path`, and returns the imported module.

* `*sources` — the sources to publish. A `.py` file is translated first and a `.lean` file is used
  as it stands. Any other suffix, or a path that does not exist, raises `BuildError`.
* `module` — the Python module name to build. Defaults to `"pastaffi"`.
* `names` — Lean declarations to publish by full path, for Lean that carries no `'rn` suffix.
  Defaults to `None`.
* `quiet` — suppress the progress lines. Defaults to `False`.

Raises `RuntimeError` when that module name is already in `sys.modules`, because CPython keeps
one build of a module for the life of a process.

## `build`

```python
build(sources, module="pastaffi", names=None, quiet=False) -> (Path, str)
```

Does everything `load` does except the import, and returns the staged directory and the module
name. The same call backs the command line:

```bash
python3 nerodia_ffi.py demo/calc.py demo/Plain.lean --names Plain.sumSquares
```

## `translate` and `write_root`

```python
translate(py_path, quiet=False) -> Path
write_root(lean_paths, module, names=None, quiet=False) -> None
```

The two steps `build` runs before Lake. `translate` writes the Lean for one Python file into
`PastaFFI/Gen/` and returns its path. `write_root` rewrites `PastaFFI.lean` with the imports, the
`py_module` declaration and the export commands.

## `BuildError`

A subclass of `RuntimeError`, raised when a source is missing or has the wrong suffix, and when
translation, `lake build` or `lake query` fails. Its message carries the last of the failing
command's output.

## The module `load` returns

It is a real CPython extension module, so nothing is specific to PastaLean.

* `m.<name>(*args)` — call an export. Nerodia checks the argument types and the count, and raises
  `TypeError` before any Lean runs.
* `m.<name>.__doc__` — the Lean declaration's docstring.
* `dir(m)`, `help(m)` — as on any other module. An unexported name raises `AttributeError`.

There is no `call`: every export is an attribute. A name two sources both want crosses under its
Lean path with `_` for `.`, because Nerodia rejects a dotted Python name.

```python
m = nerodia_ffi.load("demo/calc.py", "demo/Plain.lean",
                     names=["Plain.sumSquares", "Plain.divisorsOf", "Plain.gcd"])
```

```text
>>> m.__name__
'pastaffi'
>>> dir(m)
['Plain_gcd', 'count_vowels', 'divisorsOf', 'drain', 'factorial', 'gcd', 'head_of', 'list_max',
 'running_total', 'sumSquares', 'tally']
>>> m.sumSquares.__doc__
'The sum of the first `n` squares.'
>>> m.nope
AttributeError: module 'pastaffi' has no attribute 'nope'
```

The build writes a stub beside the module, so the same surface can be read without loading
anything:

```python
# .lake/build/ext/pastaffi/__init__.pyi
def count_vowels(_: str, /) -> int: ...
def drain(_: Iterable[int], /) -> tuple: ...
def gcd(_1: int, _2: int, /) -> int: ...
def tally(_: dict, /) -> int: ...
def sumSquares(_: int, /) -> int:
  "The sum of the first `n` squares."
  ...
```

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

PastaLean's own `PyAny` is not among them, so a declaration whose inferred result is `PyAny`
crosses through PastaFFI and is skipped here. Of the thirty-three functions in
`FFI/PastaFFI/demo/cases.py`, thirty-two cross here and all thirty-three cross through PastaFFI.

Anything else is skipped by the namespace sweep. Naming it explicitly is an error:

```
#py_export_lean: Plain.applyTwice cannot cross the Python boundary.
        Its type is (ℕ → ℕ) → ℕ → ℕ; Nerodia must be able to marshal every argument and the result.
```

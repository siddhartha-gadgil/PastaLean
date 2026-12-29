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

namespace Docs.Pages.Ffi

#doc (Manual) "Calling Lean from Python" =>
%%%
tag := "ffi"
%%%

PastaLean translates Python into Lean so it can be proved. We currenty do not provide decompilation support for the reverse direction from PastaLean to Python, however an FFI can be used to call generated Lean from within Python. This can be useful for:

- Verifying Python code and Lean generated code via differential testing.
- In case you would like to call Lean's verified code from Python, you can use the FFI to do so, especially when you generated Lean code via any code generation tool like LLMs.

# FFI

An FFI lets Python use code compiled from Lean. After the Lean code is built, Python loads it and
calls its functions. Python does not need a Lean toolchain while the call is running.

This FFI only supports calls from Python to Lean, as a block-box function. It does not translate Lean back into Python.

PastaLean provides *PastaFFI*, a direct and simple FFI for calling Lean code from Python. Install it
with `uv pip install -e .`; the same command also installs the `pastalean` console script.
You can also use [Nerodia](https://github.com/leanprover/nerodia/) to create a CPython extension module.

Python and Lean handle values in different ways. This matters for aliasing:

- Python variables are references. If two Python variables point to the same object, changing that
  object through one variable also changes it when read through the other.
- Lean values are immutable. Lean may share the same underlying data for efficiency, but a function
  does not change the original value.
- Instead of mutating a value, Lean functions return a new value or a changed copy.
- When a Lean function accepts an object, the FFI creates a Lean value from the Python value.
  A return value is then converted from Lean back into Python.

The FFI therefore cannot expose Lean mutations directly as Python mutation. Python values and Lean
values may have different identities, even when they represent the same data. The data crossing the
boundary is shared by value: Python does not receive a live reference to Lean's internal state.

*PastaFFI* describes the installed FFI, including how libraries are loaded, how values cross the
boundary, and how errors are returned. *Nerodia* describes the alternative implementation. Both
implementations provide the same programs and results. Choose Nerodia only if you also need a
CPython wheel or native Python exceptions.

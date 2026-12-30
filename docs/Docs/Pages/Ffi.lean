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

An FFI is a bridge between Python and compiled Lean code. Python loads the compiled library and calls its functions. Python does not need a Lean toolchain when making these calls.

PastaLean provides *PastaFFI* for calling Lean code directly from Python. It is installed with the `pastalean` script.

You can also use [Nerodia](https://github.com/leanprover/nerodia/) to create a CPython extension module.

# How values cross the boundary

PastaLean uses value semantics for translated functions. When a Python function modifies a mutable value, the Lean translation creates an updated value and returns it.

When Python calls Lean, the following steps happen:

1. Python arguments are converted into Lean values.
2. Lean runs the translated function on those values.
3. The returned Lean values are converted back into Python objects.

The Python objects passed to Lean are not used directly. Lean works with copies, so it cannot change the original Python objects in place.

The translation therefore returns the function result followed by the updated values of parameters that the function modified.

```python
xs = [4, 5, 6]
total, xs = m.drain(xs)

# total is 15
# xs is []
```

The return tuple has this order:

- The function's return value first.
- Each modified parameter next, in parameter declaration order.

Use the returned value to replace the original variable. In the example above, `xs` must be assigned back from the result. If Python does not rebind `xs`, it remains `[4, 5, 6]`.

# Aliasing and shared objects

Python uses reference semantics. Two variables can refer to the same mutable object:

```python
first = [1, 2]
second = first
```

Here `first` and `second` are names for the same list. Appending with one name changes the object seen through the other name:

```python
first.append(3)
print(second)  # [1, 2, 3]
```

Lean uses separate values across the FFI boundary. Passing the same Python object to two parameters does not preserve their shared identity in Lean. The object is copied once for each parameter.

For example, suppose a translated function appends `3` to two list parameters:

```python
def add_three(a, b):
    a.append(3)
    b.append(3)
    return 0
```

In Python, passing one shared list twice has one visible append:

```python
xs = [1, 2]
add_three(xs, xs)
print(xs)  # [1, 2, 3]
```

Across the FFI, the same call decodes `xs` into two separate Lean lists. Each parameter receives an append, but the updates are not combined into the original Python object:

```python
xs = [1, 2]
result, a, b = m.add_three(xs, xs)

print(a)  # [1, 2, 3]
print(b)  # [1, 2, 3]
print(xs)  # [1, 2]
```

This happens because the FFI copies values and does not preserve aliases between parameters. Identity is not available across the boundary. Two returned lists may contain equal values but are separate Python objects. Equality is preserved, but object identity is not.

Use copies or separate variables when a function needs to distinguish shared and independent lists.

[Value semantics](REL/language/types/value-semantics/) explains the translated code model. [Heap mode](REL/implementation/heap-mode/) describes the alternative model, but it is not supported by the FFI loaders.

# Current limitations

Both FFI implementations have the following limitations:

- Heap mode is not supported. Functions translated with `--heap` use `PastaLean.Ref` values, which have no FFI decoder.
- A module-level name is exported only when it is selected explicitly. It is returned as a zero-argument callable.
- State does not carry between calls. Functions that modify a module-level name with `global` do not translate.

PastaFFI and Nerodia provide the same translated programs and results. Choose Nerodia when you need a CPython wheel or native Python exceptions.

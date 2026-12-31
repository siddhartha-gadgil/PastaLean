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

namespace Docs.Pages.Implementation.HeapMode

#doc (Manual) "Heap mode" =>
%%%
tag := "heap-mode"
%%%

Passing `--heap` swaps PastaLean's default value semantics for reference semantics, so objects
and containers are allocated in a heap and shared by reference exactly as they are in CPython.

This feature is still Experimental and under development. A full description of the heap runtime is not yet documented, however we provide a brief overview of the design and the motivation for it below.

# What happens

By default, PastaLean translates mutable Python values into Lean values. A Python list becomes
a Lean list, and a Python object becomes a Lean structure. Assigning such a value to another
name normally makes a copy. If one name changes the value, the other name does not change.

This is not how Python behaves. In Python, names are references. Consider:

```python
items = [1, 2, 3]
alias = items
alias.append(4)
print(items)  # [1, 2, 3, 4]
```

Here `items` and `alias` refer to the same list. Appending through `alias` also changes the list
seen through `items`. This is called *aliasing*: two names point to the same object.

Alias behaviour can also affect program logic. For example, passing an object to a function can
allow that function to change the original object. Normal Lean value semantics may miss this
behaviour because a function receives a copy instead of a reference.

Heap mode keeps Python's reference behaviour. Python class instances and values of type `list`,
`dict`, and `set` are stored in a heap. Each value is reached through a reference such as
`Ref α`, where `α` describes the type of value stored at that reference.

A heap operation belongs to `HeapM`, a computation that can read or update heap state and may
raise a `PyException`. The core operations are:

- `alloc` creates a heap value and returns a reference to it.
- `readRef` reads the value behind a reference.
- `writeRef` replaces that value.
- `modifyRef` reads and updates a value as one operation.

The heap also tracks its available addresses and keeps a proof that the stored values remain
well formed. These details let translated code use aliasing in the same way as Python.

# Example

A generic stack, from `example_scripts/heap/`, holding values of several types at once:

```python
class Stack:
    def __init__(self):
        self.items: list[object] = []

    def push(self, x: object):
        self.items.append(x)

    def peek(self):
        return self.items[len(self.items) - 1]
```

Because `list[object]` cannot be pinned to one concrete element type, the element is boxed as
`PyAny` and unboxed by tag dispatch on read. Under `--heap` the stack itself lives behind a
`Ref (List PyAny)`, so two names bound to the same stack observe each other's pushes.

# Why it is this way

Reference semantics are an option rather than the default because they cost reasoning power.
PastaLean's purpose is proof, and a pure, total definition is far easier to prove about than a
computation threaded through a mutable store. A value-semantics translation of a function that
does not alias anything is an ordinary equation; the heap-mode translation of the same function
is not.

The honest limitation is the proof layer. The runtime is in place, but the separation logic that
would let the proof obligations be discharged is not: there are no specifications attached to
`alloc`, `readRef` or `writeRef`, and no theorems proved across the heap examples. The runtime's
shapes were kept deliberately identical to the reference design they were ported from, so that
layer can be added later without reworking what is already here.

Until then, heap mode buys fidelity and costs provability. Reach for it when a program's
behaviour depends on aliasing and you want the twin to agree with CPython; leave it off when you
intend to prove something.

# Future directions

Heap mode is young, and the work below is planned rather than done.

*Turning it on by itself.* Right now you have to pass `--heap` yourself, and you have to know that
your program needs it. A program that never aliases anything gets nothing from heap mode, and a
program that does alias gets a wrong answer without it. The plan is to let the driver decide: look
at the program, see whether any object is reached through two names at once or handed to a function
that mutates it, and switch to reference semantics only for those programs. Everything else keeps
the value translation and stays provable.

*Covering more of Python.* The heap today holds lists, dicts, sets and class instances, which is
enough for the programs in `example_scripts/heap/`. Python shares more than that. Mutable default
arguments, captured variables in a closure, a list of lists where the inner lists are shared, and
containers that hold each other all have reference behaviour that heap mode does not yet model
fully. Each of these is a separate piece of work on the runtime and on the code generator.

*Proving things about it.* The gap described above is the one that matters most. Adding
specifications for `alloc`, `readRef` and `writeRef`, and a separation-logic layer on top of them,
would make heap-mode programs provable rather than only runnable, and would remove the choice
between fidelity and proof.

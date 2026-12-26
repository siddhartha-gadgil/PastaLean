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

namespace Docs.Pages.Language.Statements.Del

#doc (Manual) "Deleting a name" =>
%%%
tag := "statements-del"
%%%

`del container[index]` rebuilds the container without that slot; `del name` translates to
nothing, and the name stays in scope.

# Example

```python
def without_key(prices: dict[str, int]) -> dict[str, int]:
    del prices["bread"]
    return prices


def sum_then_drop(values: list[int]) -> int:
    total = sum(values)
    del values
    return total
```

```lean
def without_key := fun (prices : Std.HashMap String Int) ↦
  Id.run
    (do
      let mut prices := prices
      prices := PastaLean.pyDelItem prices "bread"
      let p'_ret_1 := (prices, prices)
      return p'_ret_1)

def sum_then_drop := fun (values : List Int) ↦
  Id.run
    (do
      let mut values := values
      let mut total : Int := PastaLean.pySum values
      let _ := ()
      return total)
```

The pair returned by `without_key` is not a mistake in the source. Deleting from a parameter
counts as mutating it, and such a function returns the parameter's exit value alongside its
declared result, so the caller can rebind what Python would have seen changed in place.

# What happens

The two forms of `del` ask for different things. Deleting a subscript asks for a container
without one of its entries, which is a value an immutable runtime can produce. Deleting a name
asks for the binding itself to disappear, which Lean offers no way to express.

The subscript form is emitted as `PastaLean.pyDelItem c i`, dispatched by the
{lean}`PastaLean.PyDelItem` typeclass, with the result assigned back over the container: a
rebuild and a rebind, exactly as `pySetItem` handles a subscript write. A container that is
itself an lvalue, as in `del self.queue[0]`, is stored back through the path an in-place method
call would use.

The name form is emitted as `let _ := ()`, a `do` element that binds nothing and does nothing;
the target is not translated at all. The name remains bound afterwards, so code that reads a
deleted name translates and runs, returning the old value where CPython raises `NameError`.
Deleting an attribute or a slice, as in `del values[1:3]`, is likewise a no-op.

## What the runtime can delete

Two {lean}`PastaLean.PyDelItem` instances exist, in
`PastaLean/PyAPI/CommonProtocols/SetItem.lean`: a `List β` indexed by `Int`, and an
`Std.HashMap κ ν` indexed by its key. The list instance normalizes a negative index to
`length + i` before erasing that position, so `del xs[-1]` drops the last element:

```python
def drop_last(xs: list[int], d: dict[str, int]) -> int:
    del xs[-1]
    del d["bread"]
    return len(xs)
```

```lean
def drop_last := fun (xs : List Int) ↦ fun (d : Std.HashMap String Int) ↦
  Id.run
    (do
      let mut xs := xs
      let mut d := d
      xs := PastaLean.pyDelItem xs (-(1 : Int))
      d := PastaLean.pyDelItem d "bread"
      let p'_ret_1 := (PastaLean.pyLen xs, (xs, d))
      return p'_ret_1)
```

Both parameters were deleted from, so both are returned alongside the declared result, in a
right-nested tuple whose first component is the function's own value. A `del` statement with
several targets, `del a, b`, becomes one `do` element per target, each lowered by the rules
above.

Note that a container with no instance — a set, or a user class defining `__delitem__` — leaves
`pyDelItem` without a resolvable instance, so the generated Lean does not elaborate. The
generator `deleteSyntax` in `PastaLean/PyGens/Core/Assign.lean` emits the same call whatever the
container is and leaves the check to instance resolution.

Where the subscript form does apply, the runtime instances agree with CPython on the failing
cases. `del xs[i]` with an index outside the list and `del d[k]` for a missing key both evaluate
to {name}`PastaLean.pyPanic`, carrying the messages
`IndexError: list assignment index out of range` and `KeyError`. A `pyPanic` is logically the
same `default` value Lean would return anyway, so nothing about the term's type changes, but it
records the error kind in `pyErrorLog`. That record is what lets `pastalean refute` report a
deletion that raises, instead of a proof being discharged about a program that in CPython never
reaches its postcondition.

## At module level

The `command` branch of `deleteSyntax` emits the declaration `def del := ()` for any target,
subscript included. Two top-level `del` statements in one module therefore declare the same name
twice and the generated file does not elaborate, and a top-level `del d[k]` has no effect on `d`.
The `term` branch is equally degenerate, emitting `()`. Inside a function body the `doElem`
branch runs, binds no name, and has neither problem.

# Why it is this way

Removing a binding is not an operation Lean has. A `let` introduces a name for the extent of the
term that follows it, and there is no term meaning "from here on, the name is not defined". Lean
also has no notion of a name that exists but is unbound, which is what CPython's deleted local
is: the slot stays in the frame and reading it raises. Modelling it would mean giving every
local an option type and a check at every read.

The subscript form survives because it is not about bindings. It is a container operation with a
value-level meaning, and the runtime computes that meaning directly: `pyDelItem` on a list
returns the list with the index erased, and on a dictionary the map with the key erased.

So `del name` is accepted rather than supported: it does not stop the surrounding program from
translating, and where the difference matters the translation does not model the program.

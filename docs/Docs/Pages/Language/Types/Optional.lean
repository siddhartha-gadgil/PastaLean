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

namespace Docs.Pages.Language.Types.Optional

#doc (Manual) "None and Optional" =>
%%%
tag := "types-optional"
%%%

Python's `None` becomes Lean's `Option.none`, and a value that may or may not be present becomes
`Option T`.

# Example

```python
from typing import Optional


def first_even(numbers: list[int]) -> Optional[int]:
    for number in numbers:
        if number % 2 == 0:
            return number
    return None


def describe(numbers: list[int]) -> str:
    found = first_even(numbers)
    if found is None:
        return "none"
    return str(found)
```

```lean
def first_even := fun (numbers : List Int) ↦
  (show Option Int from
    Id.run
      (do
        for number in (PastaLean.pyIter numbers) do
          if h_1 : number %ₚ (2 : Int) = (0 : Int) then
            return number
        return Option.none))

def describe := fun (numbers : List Int) ↦
  let found := (first_even numbers : Option Int)
  if PastaLean.pyIsNone found then "none" else PastaLean.pyStr found
```

The `show Option Int from` ascription fixes the result type once, and `return number` inside it
coerces the `Int` into the option. In `describe`, the call site records the option type on the
binding, and the `is None` test becomes a call to the protocol function.

An optional field on a class is read through `Option.getD`:

```lean
structure Node where
  value : Int
  left : Option Node
  deriving Inhabited, Repr, BEq

def left_value := fun (node : Node) ↦
  if PastaLean.pyIsNone node.left then (0 : Int) else ((node.left).getD default).value
```

`left = None` in `__init__` gives the field the type `Option Node`, and the guarded read unwraps
with the structure's derived `Inhabited` default.

# What happens

`None` in Python is a single value of its own type, and any expression may evaluate to it. Lean
has no such universal inhabitant: a term of type `Int` is an integer and nothing else. The
nearest Lean construction is `Option T`, an inductive type with two constructors, `Option.none`
for absence and `Option.some x` for a present value of type `T`. The translator maps `None` to
`Option.none` and a Python annotation of `Optional[T]` or `T | None` to `Option T`.

## How inference arrives at an option

The lattice carries `None` as its own element and `Optional[T]` as a constructor, and the join
relates them: `join none int` is `opt int`, so a function returning a value on one path and
`None` on another is given `Option Int` rather than the boxed fallback. The join over two options
is elementwise, `join (opt a) (opt b)` being `opt (join a b)`, and it absorbs: when the payloads
genuinely conflict, `opt any` collapses to `any`. A nullable dynamic value is a dynamic value,
and without the absorption the join would be non-associative, making the fixpoint depend on the
order the facts arrived in.

Rebinding a name from `None` to a value is not treated as a
[type change](REL/language/types/type-mutation/) either, so a nullable accumulator keeps one
name and one `Option` type across a loop.

At the point of return, a bare value is lifted into the option by coercion, so `return number`
inside a function of option type needs no wrapper in the emitted Lean.

## Protocols over options

Tests against `None` lower to {name}`PastaLean.pyIsNone`, a protocol function rather than a
pattern match. `PastaLean/PyAPI/CommonProtocols/IsNone.lean` gives three instances:

```leanRaw
/-- An `Optional[T]` value is `None` exactly when it is `Option.none`. -/
instance {α : Type} : PyIsNone (Option α) where isNoneVal := Option.isNone

/-- The Python `None` value itself (modelled as `Unit`) is always `None`. -/
instance : PyIsNone Unit where isNoneVal _ := true

/-- Any other value is never `None` — a concrete non-`Option` type cannot hold `None`. Low priority
so the `Option`/`Unit` (and `PyAny`, in `PyAny.lean`) instances win when they apply. -/
instance (priority := low) {α : Type} : PyIsNone α where isNoneVal _ := false
```

The low-priority catch-all is what makes `x is None` type-check on an `Int` or a `String`, as it
does in Python, where the test is meaningful on every object. The same arrangement gives `x is
None` one lowering whether `x` is an option, the `None` value itself, or a boxed value.

Several other protocols have `Option` instances that recurse into the payload, so an optional
value behaves as Python's would without being unwrapped first:

* `PyTruthy (Option α)` makes `none` falsy and `some v` as truthy as `v`, so `some 0`, `some ""`
  and `some []` are all falsy, matching `if x:` where `x` may be `None` or `0`. A lower-priority
  instance falls back to `isSome` when the payload has no truthiness of its own.
* `PyLen (Option α)` measures the payload, and on `none` raises
  `TypeError: object of type 'NoneType' has no len()`.
* `PyGetItem (Option α) ι β` unwraps and indexes, which is what makes an element read from a
  `[None] * n` placeholder list work after the slot has been filled.

## Reading through an option

Reading a field through an optional, such as a tree node's `left`, unwraps with `Option.getD`,
supplying the type's default when the option is empty. That unwrapping is total, so a read
through a `None` that would raise `AttributeError` in Python instead produces the default value
in Lean. Option-typed fields should therefore be guarded by an explicit check before they are
read, as `left_value` does. Where the check is missing, the divergence is detectable:
[refute](REL/refute/) reports it as a partiality gap, since Python raises on a witness where the
Lean model returns a default.

# Why it is this way

A Lean type must be fixed before its values exist, so a slot that sometimes holds an `Int` and
sometimes holds nothing has to say so in its type. The two candidates were `Option T` and the
boxed {lean}`PastaLean.PyAny`, whose `none` constructor also models Python's `None`. `Option T`
was chosen wherever it applies because it keeps the payload's type visible. A proof about
`first_even` can speak about the `Int` inside the option; a proof about a boxed result must
first establish which constructor the box holds.

The cost is that absence is now part of the type, and the type-checker insists on it being
handled. A Python program that reads an optional value without checking it compiles to Lean that
silently substitutes a default. Lean's totality requirement forces that: a partial projection
would need a proof of presence at every use site, which no mechanical translation of untyped
Python can supply. Note that the default is observable — the generated read is `Option.getD`, so
a proof about the function has to account for the `none` case explicitly, which is how a missing
guard surfaces during verification.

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

namespace Docs.Pages.Language.Data.Lists

#doc (Manual) "Lists" =>
%%%
tag := "data-lists"
%%%

A Python `list` becomes a Lean `List` of a single element type, and every method that mutates it
in place becomes a function returning a new list that is rebound to the same name.

# Example

```python
def running_totals(values: list[int]) -> list[int]:
    totals = []
    running = 0
    for value in values:
        running = running + value
        totals.append(running)
    return totals


def replace_head(values: list[int], value: int) -> list[int]:
    values[0] = value
    return values
```

```lean
def running_totals := fun (values : List Int) ↦
  Id.run
    (do
      let mut totals : List Int := []
      let mut running : Int := (0 : Int)
      for value in (PastaLean.pyIter values) do
        running := running +ₚ value
        totals := PastaLean.pyAppend totals running
      return totals)

def replace_head := fun (values : List Int) ↦ fun (value : Int) ↦
  Id.run
    (do
      let mut values := values
      values := PastaLean.pySetItem values (0 : Int) value
      let p'_ret_1 := (values, values)
      return p'_ret_1)
```

`replace_head` shows the threading. The Python returns one list; the Lean returns the pair
`(values, values)`, whose first component is the declared result and whose second carries the
mutated parameter back to the caller, which rebinds its own argument from it. Here the two
components happen to be the same value, because the function returns exactly the list it
mutated.

# What happens

The element type is inferred, so `list[int]` becomes `List Int`. A list of mixed element types
has no such translation and falls back to `List PyAny`, the dynamic carrier described under
types.

Lean has no mutable values, so `values.append(x)` cannot mutate. It emits
`PastaLean.pyAppend values x`, whose result is assigned back to `values`, which the surrounding
`do` block declared with `let mut`. The observable behaviour is Python's as long as no other
name refers to the same list; where Python aliases, the translation gives value semantics
instead, and that difference is real.

## Reading and writing a slot

Indexing emits `values⦋i⦌`, notation for {name}`PastaLean.pyGetItem`, whose list instance is
{name}`PastaLean.pyListGetItem`.

```leanRaw
def pyListGetItem {α : Type} [Inhabited α] (xs : List α) (idx : Int) : α :=
  let len := xs.length
  if len == 0 then
    PastaLean.pyPanic "IndexError: list index out of range"
  else
    let lenInt : Int := len
    let trueIdx := if idx < 0 then lenInt + idx else idx
    if trueIdx < 0 || trueIdx >= lenInt then
      PastaLean.pyPanic "IndexError: list index out of range"
    else
      match xs[trueIdx.toNat]? with
      | some value => value
      | none => PastaLean.pyPanic "IndexError: list index out of range"
```

A negative index counts from the end, and an index outside the range calls
{name}`PastaLean.pyPanic`. That panic is the runtime's deliberate stand-in for a raise: it
evaluates to the element type's default, like Lean's `panic!`, but it also records the error
kind, so the refutation search can report an index error as an error rather than as a wrong
number.

Item assignment goes through three separate protocols, all declared in
`PastaLean/PyAPI/CommonProtocols/SetItem.lean`. {name}`PastaLean.pySetItem` writes one slot and
is rebound. {name}`PastaLean.pyDelItem` implements `del xs[i]`, raising `IndexError` out of
range. {name}`PastaLean.pyModifyItem` applies a function to one slot and exists for the outer
levels of a nested write.

```leanRaw
class PyModifyItem (α : Type) (ι : outParam Type) (β : outParam Type) where
  modifyItem : α → ι → (β → β) → α
```

`a[i][j] = v` lowers to `a := pyModifyItem a i (fun row => pySetItem row j v)`. Written as
`pySetItem a i (pySetItem a⦋i⦌ j v)` the read of `a⦋i⦌` shares the row, so the write copies it;
on an `Array` the modify form becomes `Array.modify`, which updates in place when the array is
uniquely owned, and a two-dimensional dynamic-programming update stays constant time.

Membership emits {name}`PastaLean.pyContains`, whose list instance is `xs.contains x` and so
needs `BEq` on the element.

## The method surface

`PastaLean/PyAPI/Lists.lean` holds the list methods, and `PastaLean/Attributes.lean` maps the
Python names onto them: `append` to {name}`PastaLean.pyAppend`, `extend` to
{name}`PastaLean.pyExtend`, `reverse` to {name}`PastaLean.pyReverse`, `copy` to
{name}`PastaLean.pyCopy`, with `pop`, `count`, `find`, `index` and `clear` going to the shared
protocols of the same names. The remaining operations each record a decision about Python's
error behaviour.

```leanRaw
/-- API for `list.remove(elem)`: drop the FIRST equal element. Python raises `ValueError` when the
element is absent. -/
def pyListRemove [DecidableEq α] (xs : List α) (elem : α) : List α :=
  match xs.findIdx? (fun x => x = elem) with
  | some idx => xs.eraseIdx idx
  | none => pyPanic "ValueError: list.remove(x): x not in list"

def pyListFind [DecidableEq α] (xs : List α) (elem : α) : Int :=
  match xs.findIdx? (fun x => x = elem) with
  | some idx => idx
  | none => -1

/-- API runtime surface for Python `insert()`. -/
def pyListInsert (xs : List α) (idx : Int) (elem : α) : List α :=
  if 0 <= idx then
    let natIdx := idx.toNat
    if natIdx <= xs.length then
      xs.take natIdx ++ [elem] ++ xs.drop natIdx
    else
      xs ++ [elem]
  else
    -- Python prepends when given a negative index
    [elem] ++ xs
```

`pop` is split in two, because a Python `pop` both returns an element and shortens the list, and
a pure function returns one value. `PyPopValSeq` supplies the element and `PyPopRestSeq` supplies
the remaining list, and codegen emits both against the same receiver.

`PastaLean/PyAPI/Lists.lean` also carries the facts proved about these functions, which a proof
obligation over list code can cite directly: `pyAppend_length_increase_one`,
`pyListExtend_length`, `pyListPop_length_decrease_one`, `pyListCount_increase_one`,
`pyListCount_extend`, `pyInsert_length_increase_one` and `pyListReverse_involution`.

## Threading a mutated parameter

A list parameter that a function mutates is threaded out of the function. The caller's copy
would otherwise not see the write, so the function returns a pair: its own result alongside the
final value of the mutated parameter.

# Why it is this way

A `List` is an inductive type. It comes with a recursor, so induction over a list is available
without being constructed, and Mathlib has already proved the lemmas a proof about `append`,
`length` or `map` needs. Nothing comparable exists for a mutable buffer, which would have to be
modelled as state and reasoned about through a separate theory.

Immutability forces the rebinding style, and the rebinding style in turn forces the parameter
threading: without it, a function that mutates its argument would compile and silently lose the
write. Returning the mutated parameter makes the dataflow explicit, at the cost of a Lean
signature that no longer matches the Python one slot for slot.

{name}`PastaLean.pyAppend` is deliberately monomorphic on `List` where the other container
operations are protocols. A protocol would leave the container a stuck metavariable for an
untyped receiver, such as a nested helper's threaded accumulator, and the `Array` append of the
runnable twin is selected by codegen rather than by instance resolution in any case.

The cost of `List` is asymptotic rather than semantic, and it is paid only when the program
runs. Appending to a `List` is linear, so a build-by-append loop is quadratic. That is why a
second backing exists for the runnable twin, described under the page on sequence backing.

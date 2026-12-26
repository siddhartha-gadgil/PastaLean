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

namespace Docs.Pages.Language.Types.TypeMutation

#doc (Manual) "When a name changes type" =>
%%%
tag := "types-type-mutation"
%%%

A Python name rebound at a different type becomes a new Lean binding, and a name bound at
different types on different branches becomes one boxed binding the branches write into.

# Example

```python
def summarize(value: int):
    report = value
    report = "value is " + str(report)
    return report


def tally(flag: bool):
    seen = 0
    if flag:
        seen = "many"
    return seen
```

```lean
def summarize := fun (value : Int) ↦
  let report := (value : Int)
  let report'v1 := ("value is " +ₚ PastaLean.pyStr report : String)
  report'v1

def tally := fun (flag : Bool) ↦
  (show PastaLean.PyAny from
    Id.run
      (do
        let mut seen : Int := (0 : Int)
        let mut seen'v2 : PyAny := default
        if h_1 : PastaLean.pyTruthy flag then
          let mut seen'v1 : String := "many"
          seen'v2 := seen'v1
        else
          seen'v2 := seen
        return (seen'v2 : PastaLean.PyAny)))
```

`summarize` keeps both versions concrete: `report : Int` and `report'v1 : String`. Nothing is
boxed, and the definition is tagged for the automation.

`tally` shows the join. Where Python had one name there are now `seen` at `Int`, `seen'v1` at
`String` inside the branch, and `seen'v2` at `PyAny` holding whichever arrived. The `else` arm
is generated even though Python wrote none, because the join variable must be assigned on every
path. The definition is tagged `@[simp]` without `taste_ingr`, the marker of a boxed result.

Not every reassignment produces a version:

```python
def widen(n: int) -> float:
    total = n
    total = total / 2
    return total


def retype(digits: str) -> int:
    parts = list(digits)
    parts = list(map(int, parts))
    return sum(parts)
```

```lean
def widen := fun (n : Int) ↦
  (show Rat from
    let total := n
    let total := total /ₚ (2 : Int)
    total)

def retype := fun (digits : String) ↦
  let parts := (PastaLean.pyList digits : List String)
  let parts'v1 := (PastaLean.pyList (PastaLean.pyMap PastaLean.pyInt parts) : List Int)
  PastaLean.pySum parts'v1
```

`widen` reuses the name `total` twice, shadowing rather than versioning, because `int` to
`float` is a widening inside Python's numeric tower. `retype` changes a `list[str]` into a
`list[int]`, which is a genuine type change, so the second binding is `parts'v1`.

# What happens

Python names are slots in a namespace, not typed declarations, so `report = value` followed by
`report = "value is " + str(report)` is unremarkable: the slot holds an integer, then a string.
Lean has no such slot. A `let` binding fixes its type when it is introduced, and a `let mut`
variable can only be reassigned at the type it was declared with.

## Versioning

Where the rebinding is straight-line, the translator renames. The pass lives in
`TypeInfer/Solve/SSA.lean` and runs after desugaring and before stamping, so the later passes
type each version cleanly. The second assignment introduces a fresh binding, `report'v1`, with
its own type, and later reads of `report` refer to whichever version is in scope at that point.
The original name carries no apostrophe and each new version is `x'v1`, `x'v2`, and so on; the
apostrophe makes those names invalid Python identifiers, so a generated version can never collide
with one the programmer wrote.

Standard static single assignment versions a variable at every assignment. This pass versions
only when a reassignment changes the type, so an ordinary `let mut` counter or accumulator keeps
its name and stays a single mutable binding:

```leanRaw
partial def isTypeMutation : PyType → PyType → Bool
  | old, new =>
    if old == new then false
    else if old == .unknown || new == .unknown || old == .any || new == .any then false
    else
      let numeric : PyType → Bool
        | .int | .bool | .float => true | _ => false
      if numeric old && numeric new then false
      else match old, new with
        | .list a, .list b => isTypeMutation a b
        | .set a, .set b => isTypeMutation a b
        | .none, _ | _, .none => false
        | .opt _, _ | _, .opt _ => false
        | _, _ => true
```

An `unknown` on either side is a refinement rather than a change. A move within the numeric tower
is a widening. Containers recurse, so `list[str]` to `list[int]` does count. The `none` and `opt`
arms are the subtle case: `x = None` followed by `x = v` is Optional-widening, and versioning it
would be wrong inside a loop, where the loop-carried merge is unmodelled and the accumulator
would silently stay `none`. Leaving it un-versioned keeps `x` an `Option` and hands it to the
[nullable lowering](REL/language/types/optional/).

Contracts are ordinary expressions, so `Requires`, `Ensures`, `Invariant` and `Decreases` are
rewritten to the freshest version live at their position.

## Joining

Renaming is not available where control flow joins. If one branch assigns a string and the other
leaves an integer in place, the code after the branch reads a single name that must have a
single Lean type. The translator hoists a join variable before the branch, gives it the type
that inference computed for the merge, and has each branch assign into it. When the branches
agree on a type, the join variable has that type. When they disagree, the join is `any` and the
variable is declared `PyAny`, initialised to `default`, which for that type is
{name}`PastaLean.emptyPyAny`, Python's `None`. Each branch's own assignment keeps its concrete
type and is boxed at the point where it flows into the join.

The merge type comes from `PyType.join`, so the same widening rules apply there: a branch
yielding `int` and a branch yielding `float` merge to `float` and stay concrete, and a branch
yielding `None` against a branch yielding `int` merges to `Optional[int]`. Only a genuine
conflict such as `int` against `str` reaches `any`.

# Why it is this way

Lean's binders are typed at the point of introduction, and no analysis changes that. The
straight-line case loses nothing, since versioning a name is a syntactic rewrite that preserves
both meaning and types. Refusing the branching case would reject a pattern common in real
Python, such as a sentinel string standing in for a count.

Boxing the join is the honest translation: the program really does have a value whose type
depends on a runtime condition, and `PyAny` is the type that says so. Picking one branch's type
and coercing the other would silently change what the program computes. The cost is confined to
the one variable that varies, and the missing `taste_ingr` tag records where the proof was lost.

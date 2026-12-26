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

namespace Docs.Pages.Language.Data.Sets

#doc (Manual) "Sets" =>
%%%
tag := "data-sets"
%%%

A Python `set` becomes {lean}`PastaLean.PySet`, a structure that pairs an insertion-ordered
array with a hash index, so membership is constant time and iteration order still matches
Python's.

# Example

```python
def distinct(values: list[int]) -> set[int]:
    seen = set()
    for value in values:
        seen.add(value)
    return seen


def shared(left: set[int], right: set[int]) -> set[int]:
    return left & right


def is_new(seen: set[int], value: int) -> bool:
    return value not in seen
```

```lean
def distinct := fun (values : List Int) ↦
  Id.run
    (do
      let mut seen : PastaLean.PySet Int := PastaLean.pySetFromList []
      for value in (PastaLean.pyIter values) do
        seen := PastaLean.pySetAdd seen value
      return seen)

def shared := fun (left : PastaLean.PySet Int) ↦ fun (right : PastaLean.PySet Int) ↦
  PastaLean.pyBitAnd left right

def is_new := fun (seen : PastaLean.PySet Int) ↦ fun (value : Int) ↦
  !(PastaLean.pyContains seen value)
```

`seen.add(value)` is an assignment, like every other container mutation: the set is a value,
`pySetAdd` returns the new one, and the `let mut` binder takes it.

# What happens

`set[int]` becomes `PastaLean.PySet Int`. The element type needs `BEq` and `Hashable`, which
Python's own hashability requirement already implies. An empty `set()` becomes
`PastaLean.pySetFromList []`.

## The structure

```leanRaw
structure PySet (α : Type) [BEq α] [Hashable α] where
  /-- Insertion order, backed by an `Array` so `add` is O(1) amortized (a `List` end-append is O(n),
  which reintroduces O(n²) over a membership loop). Observations convert to a list once via `toList`. -/
  order : Array α
  mem : Std.HashSet α

/-- The Python-visible iteration order (insertion order). O(n), evaluated once per observation. -/
def PySet.toList (s : PySet α) : List α := s.order.toList

/-- Insert `x` if not already present, keeping insertion order (O(1) amortized). -/
def PySet.insert (s : PySet α) (x : α) : PySet α :=
  if s.mem.contains x then s else ⟨s.order.push x, s.mem.insert x⟩
```

The field `order` holds the elements in the order they were first inserted; the field `mem`
answers membership and decides whether an insertion is new. The two fields cannot disagree,
because only `PySet.insert` writes either of them.

Which field an operation reads is visible in the instance block of
`PastaLean/PyAPI/Sets.lean`.

```leanRaw
instance : PyContains (PySet α) α where contains s x := s.mem.contains x
instance : PyLen (PySet α) where pyLen s := s.toList.length
instance : PyIterable (PySet α) α where toPyList s := s.toList
instance : PyTruthy (PySet α) where truthy s := !s.toList.isEmpty
instance : PyClear (PySet α) where pyClear := pySetClear
instance : PyRemove (PySet α) α where pyRemove := pySetRemove
instance : PyUpdate (PySet α) (PySet α) where pyUpdate := pySetUpdate
instance : BEq (PySet α) where beq a b := pySetEq a b
```

Only `PyContains` reads `mem`. Everything that observes order — iteration, `len`, truthiness,
printing, conversion to JSON — goes through `PySet.toList`, and the `ForIn` instance forwards a
`for` loop to the same list. Printing follows CPython's spelling, so an empty set prints as
`set()` rather than as `{}`.

## Methods and operators

Methods map to runtime functions in the usual way: `add` to {name}`PastaLean.pySetAdd`, `discard`
to {name}`PastaLean.pySetDiscard`, `remove` to {name}`PastaLean.pySetRemove`. The difference
between the last two is the whole of Python's difference between them.

```leanRaw
/-- Python `s.discard(x)`: remove `x` if present (no error if absent). -/
def pySetDiscard (s : PySet α) (x : α) : PySet α :=
  ⟨s.order.filter (fun y => y != x), s.mem.erase x⟩

/-- Python `s.remove(x)`: drop `x`, raising `KeyError` when absent. This is the whole difference
from `discard`, which is silent. -/
def pySetRemove (s : PySet α) (x : α) : PySet α :=
  if s.mem.contains x then pySetDiscard s x
  else pyPanic "KeyError: set.remove(x): x not in set"
```

The set operators do not get functions of their own. Python writes intersection as `&`, which is
bitwise-and, so it emits {name}`PastaLean.pyBitAnd`, and the instance for `PySet` performs the
intersection. Union through `|` emits {name}`PastaLean.pyBitOr`, symmetric difference through `^`
emits {name}`PastaLean.pyBitXor`, and difference through `-` goes to `-ₚ`, whose `PyHSub`
instance for `PySet` is set difference. The method spellings `union`, `intersection`,
`difference` and `symmetric_difference` reach the same four functions, as do the predicates
`issubset`, `issuperset` and `isdisjoint`. Membership and `len` are the shared protocols
`pyContains` and `pyLen`, and `not in` emits a boolean negation of the former.

Every binary operation keeps the insertion order of its left operand: union appends the new
elements of the right set after the left set's own, and intersection and difference are filters
over `order`. Equality ignores order, since Python's does.

```leanRaw
/-- Python set equality `a == b`: same elements, order-independent. -/
def pySetEq (a b : PySet α) : Bool :=
  a.toList.length == b.toList.length && a.toList.all (fun x => b.contains x)
```

`set.pop()` removes an arbitrary element, which the runtime takes to be the last of `order`,
reusing the list `pop` through `PyPopValSeq` and `PyPopRestSeq`. `sorted(s)` reuses the list sort
over `toList` through the `PySort (PySet α) α` instance.

# Why it is this way

An earlier representation backed a set with a plain list. Iteration order was then correct by
construction, but membership was a linear scan, so the common pattern of adding to a set inside
a loop over the same data was quadratic. The present structure keeps the list semantics as the
observable behaviour and adds the hash index underneath for speed. Because every order-observing
operation still delegates to `toList`, adding the index changed how fast the program runs and
nothing about what it computes.

`order` is an `Array` rather than a `List` for the same reason. A `List` end-append is linear, so
a set built element by element inside a loop would be quadratic again in the field that was
introduced to make it fast.

Ordering was kept here and not for dictionaries because the pressures differ. A set is used as a
working collection whose contents get printed or iterated, and an order that drifts from
CPython's would show up in the differential run against the original Python. A dictionary is
more often read by key, where order is invisible, and the standard library's map arrives with
its lemmas already proved.

Routing `&` through `pyBitAnd` rather than a dedicated intersection function follows the
project's general rule about overloaded syntax: Python gives one operator several meanings, and
the meaning is selected by the operand type, so the generator emits one name and the runtime
instance decides. Were the generator to choose, it would have to know the operand types, which
at the point the syntax is produced it often does not.

import PastaLean.Imports
import PastaLean.PyAPI.CommonProtocols.Iterable
import PastaLean.PyAPI.CommonProtocols.Length
import PastaLean.PyAPI.CommonProtocols.Membership
import PastaLean.PyAPI.CommonProtocols.Truthy
import PastaLean.PyAPI.CommonProtocols.Pop
import PastaLean.PyAPI.CommonProtocols.Sorting
import PastaLean.PyAPI.CommonProtocols.Clear
import PastaLean.PyAPI.CommonProtocols.Remove
import PastaLean.PyAPI.CommonProtocols.Update
import PastaLean.PyAPI.PyPrint
import PastaLean.PyAPI.Operators
import PastaLean.PyAPI.SetOrder

namespace PastaLean

/-!
Python-style sets.

A set is an insertion-ordered `Array` of its elements (`order`) paired with a `Std.HashSet` index (`mem`)
used for `in`/`add`, so membership and insertion are O(1) instead of O(n).

CPython iterates a set in the slot order of its hash table, which is neither insertion order nor sorted
order. Every order-observing protocol (iteration, printing, JSON, `pop`, and the element order of the
set operators' results) therefore reads `PySetObservedOrder.observe s.toList`. For element types CPython
hashes deterministically (`Int`, `Bool`) that replays the insertions into a model of CPython's table
(`SetOrder.lean`); for every other element type it is the insertion order. `str` and `bytes` hash with a
per-process random seed in CPython, so their iteration order has no fixed value to model.

The replay does not model deletions: CPython leaves dummy entries that shift later probes, so a set that
has had elements removed can iterate differently from CPython. Operations that do not depend on order
(`len`, membership, equality, subset tests, `sorted`) never read `observe`.

Elements need `BEq` and `Hashable` (Python set elements are hashable anyway). Like the other container
runtimes these are immutable values: `s.add(x)` rebuilds the set and codegen reassigns the variable.
-/

structure PySet (α : Type) [BEq α] [Hashable α] where
  /-- Insertion order, backed by an `Array` so `add` is O(1) amortized (a `List` end-append is O(n),
  which reintroduces O(n²) over a membership loop). Observations convert to a list once via `toList`. -/
  order : Array α
  mem : Std.HashSet α

variable {α : Type} [BEq α] [Hashable α]

def PySet.empty : PySet α := ⟨#[], ∅⟩

/-- The elements in insertion order. O(n), evaluated once per observation. The Python-visible iteration
order is `PySetObservedOrder.observe` of this list. -/
def PySet.toList (s : PySet α) : List α := s.order.toList

instance : Inhabited (PySet α) := ⟨PySet.empty⟩
instance : EmptyCollection (PySet α) := ⟨PySet.empty⟩

/-- Insert `x` if not already present, keeping insertion order (O(1) amortized). -/
def PySet.insert (s : PySet α) (x : α) : PySet α :=
  if s.mem.contains x then s else ⟨s.order.push x, s.mem.insert x⟩

def PySet.contains (s : PySet α) (x : α) : Bool := s.mem.contains x

/-- Build a set from a list, dropping duplicates (used for `{a, b, c}` literals and `set(xs)`). A display
is replayed in source order, which is CPython's insertion order for a display with a non-constant element
or at most two elements. CPython builds an all-constant display of more than two elements by merging a
frozenset constant into a table that is presized only for more than four constants. The model does not
replay that merge (see `SetOrder.lean`). -/
def pySetFromList (xs : List α) : PySet α :=
  xs.foldl (fun acc x => acc.insert x) PySet.empty

/-- Python `set(iterable)` for any iterable, normalized through `pyIter`. -/
def pySet {β : Type} [PyIterable β α] (xs : β) : PySet α :=
  pySetFromList (pyIter xs)

/-- Python `s.add(x)`: insert `x` if not already present. -/
def pySetAdd (s : PySet α) (x : α) : PySet α := s.insert x

/-- Python `s.discard(x)`: remove `x` if present (no error if absent). -/
def pySetDiscard (s : PySet α) (x : α) : PySet α :=
  ⟨s.order.filter (fun y => y != x), s.mem.erase x⟩

/-- Python `s.remove(x)`: drop `x`, raising `KeyError` when absent. This is the whole difference
from `discard`, which is silent. -/
def pySetRemove (s : PySet α) (x : α) : PySet α :=
  if s.mem.contains x then pySetDiscard s x
  else pyPanic "KeyError: set.remove(x): x not in set"

/-- Python `s.clear()`: the empty set. -/
def pySetClear (_ : PySet α) : PySet α := PySet.empty

/-! ### Binary set operations (`|`, `&`, `-`, `^`). Each builds its result the way CPython inserts the
elements, so iterating the result follows CPython's table for the result. -/

/-- Python set union `a | b`: elements in either set. CPython copies `a` and then inserts the elements
of `b` in `b`'s iteration order. -/
def pySetUnion [PySetObservedOrder α] (a b : PySet α) : PySet α :=
  (PySetObservedOrder.observe b.toList).foldl (fun acc x => acc.insert x) a

/-- Python set intersection `a & b`: elements in both sets. CPython walks the smaller operand in its
iteration order (the right-hand one when the sizes are equal) and keeps the elements the other contains. -/
def pySetIntersection [PySetObservedOrder α] (a b : PySet α) : PySet α :=
  let (walked, other) := if a.order.size < b.order.size then (a, b) else (b, a)
  pySetFromList ((PySetObservedOrder.observe walked.toList).filter (fun x => other.contains x))

/-- Python set difference `a - b`: elements of `a` not in `b`. The surviving elements are replayed in
`a`'s iteration order into a fresh table, which for `a - b` and `a.difference(b)` is CPython's order
when `len(a) >> 2 <= len(b)`. When `a` is larger, CPython copies `a`'s table and discards the elements
of `b` in place, and the order can differ; the model does not replay that branch. The statement
`a -= b` lowers to this function too, but the replay does not model it: CPython runs it in place on
the table of `a` whatever the sizes (see `SetOrder.lean`). -/
def pySetDifference [PySetObservedOrder α] (a b : PySet α) : PySet α :=
  pySetFromList ((PySetObservedOrder.observe a.toList).filter (fun x => !b.contains x))

/-- Python symmetric difference `a ^ b`: elements in exactly one of the two sets. The order is
approximate: CPython copies `b` and then adds and removes the elements of `a` in place, which leaves
dummy entries this model does not replay. -/
def pySetSymmetricDifference [PySetObservedOrder α] (a b : PySet α) : PySet α :=
  pySetUnion (pySetDifference a b) (pySetDifference b a)

/-- Python set equality `a == b`: same elements, order-independent. -/
def pySetEq (a b : PySet α) : Bool :=
  a.toList.length == b.toList.length && a.toList.all (fun x => b.contains x)

/-- Python subset `a <= b`: every element of `a` is in `b`. -/
def pySetSubset (a b : PySet α) : Bool := a.toList.all (fun x => b.contains x)

/-- Python proper subset `a < b`. -/
def pySetProperSubset (a b : PySet α) : Bool :=
  pySetSubset a b && !pySetEq a b

/-- Python `a.issuperset(b)`: every element of `b` is in `a`. -/
def pySetSuperset (a b : PySet α) : Bool := pySetSubset b a

/-- Python `a.isdisjoint(b)`: `a` and `b` share no element. -/
def pySetIsDisjoint (a b : PySet α) : Bool := a.toList.all (fun x => !b.contains x)

/-- Python `s.update(t)`: absorb `t`'s elements, keeping `s`'s insertion order first. -/
def pySetUpdate (s t : PySet α) : PySet α := pySetUnion s t

/-! ### Protocol instances: order-observing ones read `PySetObservedOrder.observe`; the rest read only
`toList` or `mem`. -/

instance : PyContains (PySet α) α where contains s x := s.mem.contains x
instance : PyLen (PySet α) where pyLen s := s.toList.length
instance [PySetObservedOrder α] : PyIterable (PySet α) α where
  toPyList s := PySetObservedOrder.observe s.toList
instance : PyTruthy (PySet α) where truthy s := !s.toList.isEmpty
instance : PyClear (PySet α) where pyClear := pySetClear
instance : PyRemove (PySet α) α where pyRemove := pySetRemove
instance : PyUpdate (PySet α) (PySet α) where pyUpdate := pySetUpdate
instance : BEq (PySet α) where beq a b := pySetEq a b

instance [PyPrintable α] [PySetObservedOrder α] : PyPrintable (PySet α) where
  pyStringify s :=
    if s.toList.isEmpty then "set()"
    else "{" ++ String.intercalate ", " ((PySetObservedOrder.observe s.toList).map PyPrintable.pyStringify) ++ "}"

instance [Lean.ToJson α] [PySetObservedOrder α] : Lean.ToJson (PySet α) where
  toJson s := Lean.toJson (PySetObservedOrder.observe s.toList)

instance [Lean.FromJson α] : Lean.FromJson (PySet α) where
  fromJson? j := do
    let xs ← Lean.fromJson? (α := List α) j
    pure (pySetFromList xs)

instance {m : Type → Type} [Monad m] [PySetObservedOrder α] : ForIn m (PySet α) α where
  forIn s init f := forIn (PySetObservedOrder.observe s.toList) init f

/-! The binary set operators reuse the surface names of the integer bitwise operators and `-`. -/
/-- `set.pop()` removes the first element of the set's iteration order, which is the first live slot of
CPython's table for a set that has not been popped before. A set's `pop` takes no index, so the index
the list `pop` default passes is ignored. -/
instance [PySetObservedOrder α] : PyPopRestSeq (PySet α) where
  popRestAt s _ := pySetFromList ((PySetObservedOrder.observe s.toList).drop 1)
instance [Inhabited α] [PySetObservedOrder α] : PyPopValSeq (PySet α) α where
  popValAt s _ := (PySetObservedOrder.observe s.toList).headD default

/-- `sorted(s)` on a set returns a sorted list (reuse the list sort on `toList`). -/
instance [Ord α] : PySort (PySet α) α where pySort s := pySort s.toList

instance [PySetObservedOrder α] : PyBitAnd (PySet α) (PySet α) (PySet α) where bitAnd := pySetIntersection
instance [PySetObservedOrder α] : PyBitOr (PySet α) (PySet α) (PySet α) where bitOr := pySetUnion
instance [PySetObservedOrder α] : PyBitXor (PySet α) (PySet α) (PySet α) where bitXor := pySetSymmetricDifference
instance [PySetObservedOrder α] : PyHSub (PySet α) (PySet α) (PySet α) where hSub := pySetDifference

end PastaLean

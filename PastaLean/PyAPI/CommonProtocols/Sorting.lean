import PastaLean.Imports
import PastaLean.PyAPI.CommonProtocols.Iterable

namespace PastaLean

/--
Protocol for Python-style sorting.

This models builtin `sorted(...)` rather than in-place `list.sort()`. Different runtime
types may expose different underlying element collections, but the public result is a
sorted list of elements.

The element type `β` is an `outParam` (not an associated type) so the result type of
`pySort value` reduces to a concrete `List β` once the container is known — an associated
`Elem` projection would stay stuck and break downstream resolution (e.g. `BEq`/`Hashable`
on a sorted dict key).
-/
class PySort (α : Type) (β : outParam Type) where
  pySort : α → List β

/--
Public runtime surface for Python-style sorting.

Codegen can target `pySort` as one stable name; individual runtime types extend the
behavior by adding `PySort` instances.
-/
def pySort {α β : Type} [PySort α β] (value : α) : List β :=
  PySort.pySort value

/-- Lexicographic ordering on pairs, matching Python's tuple comparison (compare first
components, break ties by the second). This makes `sorted`/`min`/`max`/`<` over tuples — e.g.
`sorted(zip(a, b))` — resolve, since Lean provides no default `Ord` on `α × β`. -/
instance instPyOrdProd [Ord α] [Ord β] : Ord (α × β) where
  compare p q := match compare p.1 q.1 with
    | Ordering.eq => compare p.2 q.2
    | o => o

/-- Boolean comparison derived from `Ord`, suitable for `mergeSort`. -/
def pyOrdLe [Ord α] (a b : α) : Bool :=
  compare a b != Ordering.gt

namespace Generic

/-- Python's `<` on the element type of a library PastaLean converted *generically*
(`--generic-element`), where inference knows nothing about the element beyond "it is ordered".
Derived from `Ord`, because Python compares tuples lexicographically and `instPyOrdProd` does, while
Lean's `<` on a product is the (non-linear) product order. `PyAny` overrides it with its own `<`. -/
class PyOrd (α : Type) where
  blt : α → α → Bool

instance (priority := low) {α : Type} [Ord α] : PyOrd α := ⟨fun a b => compare a b == Ordering.lt⟩

/-- `scoped`, so this extra `LT` reaches only the generated library modules that `open scoped
PastaLean.Generic`; everywhere else `<` keeps whatever instance it already had. -/
scoped instance (priority := low) {α : Type} [PyOrd α] : LT α := ⟨fun a b => PyOrd.blt a b = true⟩

scoped instance (priority := low) {α : Type} [PyOrd α] (a b : α) : Decidable (a < b) :=
  inferInstanceAs (Decidable (PyOrd.blt a b = true))

/-- Python's `<=`, the `≤` counterpart of `PyOrd`. A contract that compares with `<=` lowers to
Lean's `≤`, and `Ord` alone supplies no `LE`, so without this no generically-converted library can
carry an ordering contract at all. `PyAny` overrides it, and must: its order is PARTIAL (`cmp` is
`none` on mismatched tags, which is Python raising `TypeError` on `1 < "a"`), whereas `Ord PyAny`
collapses incomparable to `.eq` — deriving `PyAny`'s `≤` from the default below would silently make
`1 ≤ "a"` true and quietly discharge every comparability side condition. -/
class PyLe (α : Type) where
  ble : α → α → Bool

instance (priority := low) {α : Type} [Ord α] : PyLe α := ⟨fun a b => (compare a b).isLE⟩

scoped instance (priority := low) {α : Type} [PyLe α] : LE α := ⟨fun a b => PyLe.ble a b = true⟩

scoped instance (priority := low) {α : Type} [PyLe α] (a b : α) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (PyLe.ble a b = true))

/-- `a` and `b` compare at all. Python raises `TypeError` on `1 < "a"` rather than answering, and
there both directions are false — so this is strictly weaker than the totality a linear order has. -/
def Cmp {α : Type} [PyLe α] (a b : α) : Prop := a ≤ b ∨ b ≤ a

/-- The order facts a proof about a generically-converted container needs, and no more. They are
assumed rather than derived because Python's order is PARTIAL — `PyAny.cmp` is `none` on mismatched
tags, which is `TypeError` on `1 < "a"` — so neither `≤` nor `<` is a `LinearOrder` here, and `Ord`
alone is lawless: a `compare` that is not transitive, or that disagrees with its own swap, still
satisfies every instance above while making all three facts below false. `Cmp` stands in for the
totality the order does not have. -/
class LawfulPyOrd (α : Type) [PyOrd α] [PyLe α] where
  ble_trans {a b c : α} : a ≤ b → b ≤ c → a ≤ c
  lt_le {a b : α} : a < b → a ≤ b
  not_lt_le {a b : α} : (a ≤ b ∨ b ≤ a) → ¬ a < b → b ≤ a

end Generic

/-- Mathlib's order on `α × β` is component-wise. These higher-priority instances make `<`, `<=`,
`>` and `>=` on tuples lexicographic, as `instPyOrdProd` and Python are. -/
instance (priority := high) instPyProdLT [Ord α] [Ord β] : LT (α × β) where
  lt p q := compare p q = Ordering.lt

instance (priority := high) instPyProdLE [Ord α] [Ord β] : LE (α × β) where
  le p q := compare p q ≠ Ordering.gt

instance (priority := high) instPyProdDecidableLT [Ord α] [Ord β] (p q : α × β) : Decidable (p < q) :=
  inferInstanceAs (Decidable (compare p q = Ordering.lt))

instance (priority := high) instPyProdDecidableLE [Ord α] [Ord β] (p q : α × β) : Decidable (p ≤ q) :=
  inferInstanceAs (Decidable (compare p q ≠ Ordering.gt))

/--
Python `sorted(iterable, key=…, reverse=…)` / `list.sort(key=…, reverse=…)`.

Sorts the iterable's elements by a projected key. `List.mergeSort` is stable, matching
Python: elements comparing equal under `key` keep their original relative order, and that
holds for `reverse := true` as well (we negate the strict comparison, not the whole list, so
equal keys are *not* re-reversed). When `reverse` is `false` the `key`-less form is just
`key := id`.
-/
def pySortBy {α β γ : Type} [PyIterable α β] [Ord γ]
    (key : β → γ) (reverse : Bool := false) (xs : α) : List β :=
  let le := fun a b =>
    let c := compare (key a) (key b)
    if reverse then c != Ordering.lt else c != Ordering.gt
  (pyIter xs).mergeSort le

/-- `sorted(xs, key=functools.cmp_to_key(f))` — sort by a Python 3-way comparator, where `f a b`
is negative when `a` sorts first. Stable like `pySortBy`: `≤` keeps the original order on ties, and
`reverse` flips the strict comparison only. -/
def pySortByCmp {α β : Type} [PyIterable α β]
    (cmp : β → β → Int) (reverse : Bool := false) (xs : α) : List β :=
  let le := fun a b => if reverse then decide (0 ≤ cmp a b) else decide (cmp a b ≤ 0)
  (pyIter xs).mergeSort le

/-- Sorting a list returns its elements in ascending order. -/
instance [Ord α] : PySort (List α) α where
  pySort xs := xs.mergeSort pyOrdLe

/-- Sorting an array sorts its elements after converting to a list. -/
instance [Ord α] : PySort (Array α) α where
  pySort xs := xs.toList.mergeSort pyOrdLe

/--
Sorting a string follows Python `sorted(str)` semantics and returns the characters in ascending
order as one-character strings (Python has no character type, so `sorted(s)` is a list of
length-1 `str`s).
-/
instance : PySort String String where
  pySort s := (s.toList.map (·.toString)).mergeSort pyOrdLe

/--
Sorting a dictionary follows Python `sorted(dict)` semantics and sorts the keys.
-/
instance {β : Type} [Ord α] [BEq α] [Hashable α] : PySort (Std.HashMap α β) α where
  pySort m := (m.toList.map Prod.fst).mergeSort pyOrdLe

/--
Sorting a homogeneous 2-tuple returns a sorted list of its elements.

This matches `sorted((a, b))` rather than preserving tuple shape.
-/
instance [Ord α] : PySort (α × α) α where
  pySort p := [p.1, p.2].mergeSort pyOrdLe

end PastaLean

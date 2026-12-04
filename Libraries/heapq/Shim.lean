import PastaLean.Imports
import PastaLean.PyAPI.CommonProtocols.Iterable

/-!
# `heapq` at an arbitrary element type

`Libraries.heapq.Converted` is the machine translation of CPython's `heapq`, but PastaLean infers
`list` for its unannotated parameters, so it is fixed to `List PyAny`. Generated programs hold
heaps of `Int`, `ℚ` and tuples, which `PyAny` cannot represent faithfully (it has no tuple, and
its list order compares stringified elements). This is the SAME algorithm — CPython's `_siftdown`
and `_siftup`, step for step — transcribed generically, so generated code gets the real heap
layout. `PALC/Libraries/heapq/shim_test.lean` pins it against the layouts `Converted` produces.
-/

namespace Libraries.heapq

variable {α : Type} [Ord α] [Inhabited α]

-- `Ord`, not `LinearOrder`: Lean's `Ord (α × β)` is lexicographic, exactly Python's tuple order,
-- whereas Mathlib's `Prod` order is the (non-linear) product order.
private def ltO (a b : α) : Bool := compare a b == .lt

/-- CPython `_siftdown`: walk `pos` up towards `startpos`, moving parents down until `newitem`
fits. The fuel bounds the walk — each step at least halves `pos`. -/
private def siftdownAux (startpos : Nat) (newitem : α) : Nat → List α → Nat → List α
  | 0, h, pos => h.set pos newitem
  | fuel + 1, h, pos =>
      if startpos < pos then
        let parentpos := (pos - 1) / 2
        let parent := h[parentpos]!
        if ltO newitem parent then siftdownAux startpos newitem fuel (h.set pos parent) parentpos
        else h.set pos newitem
      else h.set pos newitem

def siftdown (h : List α) (startpos pos : Nat) : List α :=
  siftdownAux startpos h[pos]! (pos + 1) h pos

/-- CPython `_siftup`: bubble the smaller child up to the leaf, drop `newitem` there, then sift it
back down to its resting place. -/
private def siftupAux (endpos startpos : Nat) (newitem : α) :
    Nat → List α → Nat → Nat → List α
  | 0, h, pos, _ => siftdown (h.set pos newitem) startpos pos
  | fuel + 1, h, pos, childpos =>
      if childpos < endpos then
        let rightpos := childpos + 1
        let c := if rightpos < endpos && !ltO h[childpos]! h[rightpos]! then rightpos else childpos
        siftupAux endpos startpos newitem fuel (h.set pos h[c]!) c (2 * c + 1)
      else siftdown (h.set pos newitem) startpos pos

def siftup (h : List α) (pos : Nat) : List α :=
  siftupAux h.length pos h[pos]! h.length h pos (2 * pos + 1)

/-- `heapq.heapify(x)`: sift up from the last node with a child, bottom-up. -/
def pyHeapify (xs : List α) : List α :=
  (List.range (xs.length / 2)).reverse.foldl siftup xs

/-- `heapq.heappush(h, x)`. -/
def pyHeappush (h : List α) (x : α) : List α :=
  let h := h ++ [x]
  siftdown h 0 (h.length - 1)

private def heappopPair (h : List α) : α × List α :=
  match h with
  | [] => (default, [])
  | _ =>
    let lastelt := h.getLast!
    let rest := h.dropLast
    if rest.isEmpty then (lastelt, []) else (rest[0]!, siftup (rest.set 0 lastelt) 0)

/-- The value `heappop(h)` returns: the root. -/
def pyHeappopVal (h : List α) : α := (heappopPair h).1

/-- The heap left after `heappop(h)`. -/
def pyHeappopRest (h : List α) : List α := (heappopPair h).2

/-- The value `heapreplace(h, x)` returns: the root, before the replacement. -/
def pyHeapreplaceVal (h : List α) (_x : α) : α := h.headD default

/-- The heap after `heapreplace(h, x)`. -/
def pyHeapreplaceRest (h : List α) (x : α) : List α := siftup (h.set 0 x) 0

-- `nsmallest`/`nlargest` are the iterator plumbing `Converted` does not cover; their contract is
-- just "the n smallest/largest, ordered", which a sort states directly.
private def sortAsc (xs : List α) : List α := xs.mergeSort (fun a b => (compare a b).isLE)

/-- `heapq.nsmallest(n, iterable)`: the `n` smallest elements, ascending. -/
def pyNsmallest {β : Type} [PastaLean.PyIterable β α] (n : Int) (xs : β) : List α :=
  (sortAsc (PastaLean.pyIter xs)).take n.toNat

/-- `heapq.nlargest(n, iterable)`: the `n` largest elements, descending. -/
def pyNlargest {β : Type} [PastaLean.PyIterable β α] (n : Int) (xs : β) : List α :=
  ((PastaLean.pyIter xs).mergeSort (fun a b => (compare b a).isLE)).take n.toNat

/-- `heapq.nsmallest(n, iterable, key=f)`: the `n` elements with smallest `key`. -/
def pyNsmallestKey {β γ : Type} [PastaLean.PyIterable β α] [Ord γ] (n : Int) (xs : β) (key : α → γ) : List α :=
  ((PastaLean.pyIter xs).mergeSort (fun a b => (compare (key a) (key b)).isLE)).take n.toNat

/-- `heapq.nlargest(n, iterable, key=f)`: the `n` elements with largest `key`. -/
def pyNlargestKey {β γ : Type} [PastaLean.PyIterable β α] [Ord γ] (n : Int) (xs : β) (key : α → γ) : List α :=
  ((PastaLean.pyIter xs).mergeSort (fun a b => (compare (key b) (key a)).isLE)).take n.toNat

end Libraries.heapq

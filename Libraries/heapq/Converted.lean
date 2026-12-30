/-
GENERATED — do not edit. Regenerate with:

    pastalean library Libraries/heapq --specs-out Libraries/heapq/ConvertedSpec.lean --specs-import Libraries.heapq.proofs.Contracts --specs-binder '[PastaLean.Generic.LawfulPyOrd αₚ]' --proofs Libraries/heapq/proofs/specs

Source: `Libraries/heapq/cpython/heapq_core.contracts.py`
-/

import PastaLean.PyAPI
import Libraries.passta.PasstaDef
import Std.Tactic.Do

open PastaLean
open Std.Do
open scoped PastaLean.Generic

set_option linter.all false

set_option maxHeartbeats 800000

namespace Libraries.heapq.Converted
variable {αₚ : Type} [Ord αₚ] [Inhabited αₚ] [DecidableEq αₚ] [PastaLean.Generic.PyOrd αₚ] [PastaLean.Generic.PyLe αₚ]


-- CONTRACTS COPY of `heapq_core.py` beside this file. The twelve CPython functions below are that
-- file unchanged; what is added is `from pastalean.contracts import *`, the predicates, the `Requires`/
-- `Ensures` lines, and `heapsort` (the driver from the `heapq` module docstring, as a loop rather
-- than a comprehension, since the comprehension mutates the list it is iterating over). Nothing
-- else may be edited here -- the Lean is generated from this, and only proof BODIES are hand-written.
--
-- `comparable` is not bookkeeping. `PyAny`'s order is PARTIAL -- `PyAny.cmp` is `none` on mismatched
-- tags, which is Python raising `TypeError` on `1 < "a"` -- so without it `heapify` is FALSE:
-- `[1, "a"]` sifts to `["a", 1]`, and `"a" <= 1` does not hold. The pushed item is INSIDE the
-- requirement for the same reason: `heappush([1], "a")` leaves `[1, "a"]`, which is not a heap.
def is_heap := fun (h : List αₚ) ↦
  PastaLean.pyAll
    ((PastaLean.pyRange (PastaLean.pyLen h) (1 : Int)).map fun (i : Int) =>
      decide (h⦋PastaLean.pyFloorDiv (i -ₚ (1 : Int)) (2 : Int)⦌ ≤ h⦋i⦌))

attribute [simp, taste_ingr] is_heap

def comparable := fun (h : List αₚ) ↦
  PastaLean.pyAll
    ((PastaLean.pyRange (PastaLean.pyLen h)).map fun (i : Int) =>
      PastaLean.pyAll
        ((PastaLean.pyRange (PastaLean.pyLen h)).map fun (j : Int) => decide (h⦋i⦌ ≤ h⦋j⦌) || decide (h⦋j⦌ ≤ h⦋i⦌)))

attribute [simp, taste_ingr] comparable

def perm := fun (a : List αₚ) ↦ fun (b : List αₚ) ↦
  if PastaLean.pyTruthy (PastaLean.pyLen a == PastaLean.pyLen b) then
    PastaLean.pyAll ((PastaLean.pyIter a).map fun x => PastaLean.pyCount a x == PastaLean.pyCount b x)
  else PastaLean.pyLen a == PastaLean.pyLen b

attribute [simp, taste_ingr] perm

def is_sorted := fun (h : List αₚ) ↦
  PastaLean.pyAll
    ((PastaLean.pyRange (PastaLean.pyLen h -ₚ (1 : Int))).map fun (i : Int) => decide (h⦋i⦌ ≤ h⦋i +ₚ (1 : Int)⦌))

attribute [simp, taste_ingr] is_sorted

def _siftdown := fun (heap : List αₚ) ↦ fun (startpos : Int) ↦ fun (pos : Int) ↦
  Id.run
    (do
      let mut heap := heap
      let mut pos := pos
      let mut newitem := heap⦋pos⦌
      -- Follow the path to the root, moving parents down until finding a place
      -- newitem fits.
      while (pos > startpos) do
        let mut parentpos : Int := PastaLean.pyShiftRight (pos -ₚ (1 : Int)) (1 : Int)
        let mut parent := heap⦋parentpos⦌
        if h_1 : newitem < parent then 
          heap := PastaLean.pySetItem heap pos parent
          pos := parentpos
          continue
        break
      heap := PastaLean.pySetItem heap pos newitem
      return heap)

attribute [simp, taste_ingr] _siftdown

def heappush := fun (heap : List αₚ) ↦ fun item ↦
  (do
    let mut heap := heap
    heap := PastaLean.pyAppend heap item
    heap := _siftdown heap (0 : Int) (PastaLean.pyLen heap -ₚ (1 : Int))
    return heap : Id _)

def _siftup := fun (heap : List αₚ) ↦ fun (pos : Int) ↦
  Id.run
    (do
      let mut heap := heap
      let mut pos := pos
      let mut endpos : Int := PastaLean.pyLen heap
      let mut startpos : Int := pos
      let mut newitem := heap⦋pos⦌
      -- Bubble up the smaller child until hitting a leaf.
      let mut childpos : Int := (2 : Int) *ₚ pos +ₚ (1 : Int)
      while (childpos < endpos) do
        -- Set childpos to index of smaller child.
        let mut rightpos : Int := childpos +ₚ (1 : Int)
        if h_1 : rightpos < endpos ∧ ¬heap⦋childpos⦌ < heap⦋rightpos⦌ then 
          childpos := rightpos
        -- Move the smaller child up.
        heap := PastaLean.pySetItem heap pos heap⦋childpos⦌
        pos := childpos
        childpos := (2 : Int) *ₚ pos +ₚ (1 : Int)
      -- The leaf at pos is empty now.  Put newitem there, and bubble it up
      -- to its final resting place (by sifting its parents down).
      heap := PastaLean.pySetItem heap pos newitem
      heap := _siftdown heap startpos pos
      return heap)

attribute [simp, taste_ingr] _siftup

def heappop := fun (heap : List αₚ) ↦
  (do
    let mut heap := heap
    let mut lastelt := PastaLean.pyPopValue heap
    heap := PastaLean.pyPopRest heap
    if h_1 : PastaLean.pyTruthy heap then 
      let mut returnitem := heap⦋(0 : Int)⦌
      heap := PastaLean.pySetItem heap (0 : Int) lastelt
      heap := _siftup heap (0 : Int)
      let p'_ret_1 := (returnitem, heap)
      return p'_ret_1
    let p'_ret_1 := (lastelt, heap)
    return p'_ret_1 : Id _)

def heapreplace := fun (heap : List αₚ) ↦ fun item ↦
  (do
    let mut heap := heap
    let mut returnitem := heap⦋(0 : Int)⦌
    heap := PastaLean.pySetItem heap (0 : Int) item
    heap := _siftup heap (0 : Int)
    let p'_ret_1 := (returnitem, heap)
    return p'_ret_1 : Id _)

def heappushpop := fun (heap : List αₚ) ↦ fun item ↦
  (do
    let mut heap := heap
    let mut item := item
    if h_1 : PastaLean.pyTruthy heap = true ∧ heap⦋(0 : Int)⦌ < item then 
      let p'_unpack_value_1 := (heap⦋(0 : Int)⦌, item)
      let p'_unpack_pair_1 := p'_unpack_value_1
      item := Prod.fst p'_unpack_pair_1
      heap := PastaLean.pySetItem heap (0 : Int) (Prod.snd p'_unpack_pair_1)
      heap := _siftup heap (0 : Int)
    let p'_ret_1 := (item, heap)
    return p'_ret_1 : Id _)

def heapify := fun (x : List αₚ) ↦
  (do
    let mut x := x
    let mut n : Int := PastaLean.pyLen x
    for i in (PastaLean.pyIter (PastaLean.pyReversed (PastaLean.pyRange (PastaLean.pyFloorDiv n (2 : Int))))) do
      x := _siftup x i
    return x : Id _)

def _siftdown_max := fun (heap : List αₚ) ↦ fun (startpos : Int) ↦ fun (pos : Int) ↦
  Id.run
    (do
      let mut heap := heap
      let mut pos := pos
      /-
      Maxheap variant of _siftdown
      -/
      let mut newitem := heap⦋pos⦌
      -- Follow the path to the root, moving parents down until finding a place
      -- newitem fits.
      while (pos > startpos) do
        let mut parentpos : Int := PastaLean.pyShiftRight (pos -ₚ (1 : Int)) (1 : Int)
        let mut parent := heap⦋parentpos⦌
        if h_1 : parent < newitem then 
          heap := PastaLean.pySetItem heap pos parent
          pos := parentpos
          continue
        break
      heap := PastaLean.pySetItem heap pos newitem
      return heap)

attribute [simp, taste_ingr] _siftdown_max

def _siftup_max := fun (heap : List αₚ) ↦ fun (pos : Int) ↦
  Id.run
    (do
      let mut heap := heap
      let mut pos := pos
      /-
      Maxheap variant of _siftup
      -/
      let mut endpos : Int := PastaLean.pyLen heap
      let mut startpos : Int := pos
      let mut newitem := heap⦋pos⦌
      -- Bubble up the larger child until hitting a leaf.
      let mut childpos : Int := (2 : Int) *ₚ pos +ₚ (1 : Int)
      while (childpos < endpos) do
        -- Set childpos to index of larger child.
        let mut rightpos : Int := childpos +ₚ (1 : Int)
        if h_1 : rightpos < endpos ∧ ¬heap⦋rightpos⦌ < heap⦋childpos⦌ then 
          childpos := rightpos
        -- Move the larger child up.
        heap := PastaLean.pySetItem heap pos heap⦋childpos⦌
        pos := childpos
        childpos := (2 : Int) *ₚ pos +ₚ (1 : Int)
      -- The leaf at pos is empty now.  Put newitem there, and bubble it up
      -- to its final resting place (by sifting its parents down).
      heap := PastaLean.pySetItem heap pos newitem
      heap := _siftdown_max heap startpos pos
      return heap)

attribute [simp, taste_ingr] _siftup_max

def _heappop_max := fun (heap : List αₚ) ↦
  Id.run
    (do
      let mut heap := heap
      /-
      Maxheap version of a heappop.
      -/
      let mut lastelt := PastaLean.pyPopValue heap
      heap := PastaLean.pyPopRest heap
      if h_1 : PastaLean.pyTruthy heap then 
        let mut returnitem := heap⦋(0 : Int)⦌
        heap := PastaLean.pySetItem heap (0 : Int) lastelt
        heap := _siftup_max heap (0 : Int)
        let p'_ret_1 := (returnitem, heap)
        return p'_ret_1
      let p'_ret_1 := (lastelt, heap)
      return p'_ret_1)

attribute [simp, taste_ingr] _heappop_max

def _heapreplace_max := fun (heap : List αₚ) ↦ fun item ↦
  Id.run
    (do
      let mut heap := heap
      /-
      Maxheap version of a heappop followed by a heappush.
      -/
      let mut returnitem := heap⦋(0 : Int)⦌
      heap := PastaLean.pySetItem heap (0 : Int) item
      heap := _siftup_max heap (0 : Int)
      let p'_ret_1 := (returnitem, heap)
      return p'_ret_1)

attribute [simp, taste_ingr] _heapreplace_max

def _heapify_max := fun (x : List αₚ) ↦
  Id.run
    (do
      let mut x := x
      /-
      Transform list into a maxheap, in-place, in O(len(x)) time.
      -/
      let mut n : Int := PastaLean.pyLen x
      for i in (PastaLean.pyIter (PastaLean.pyReversed (PastaLean.pyRange (PastaLean.pyFloorDiv n (2 : Int))))) do
        x := _siftup_max x i
      return x)

attribute [simp, taste_ingr] _heapify_max

-- 'heap' is a heap at all indices >= startpos, except possibly for pos.  pos
-- is the index of a leaf with a possibly out-of-order value.  Restore the
-- heap invariant.
-- The child indices of heap index pos are already heaps, and we want to make
-- a heap at index pos too.  We do this by bubbling the smaller child of
-- pos up (and so on with that child's children, etc) until hitting a leaf,
-- then using _siftdown to move the oddball originally at index pos into place.
--
-- We *could* break out of the loop as soon as we find a pos where newitem <=
-- both its children, but turns out that's not a good idea, and despite that
-- many books write the algorithm that way.  During a heap pop, the last array
-- element is sifted in, and that tends to be large, so that comparing it
-- against values starting from the root usually doesn't pay (= usually doesn't
-- get us out of the loop early).  See Knuth, Volume 3, where this is
-- explained and quantified in an exercise.
--
-- Cutting the # of comparisons is important, since these routines have no
-- way to extract "the priority" from an array element, so that intelligence
-- is likely to be hiding in custom comparison methods, or in array elements
-- storing (priority, record) tuples.  Comparisons are thus potentially
-- expensive.
--
-- On random arrays of length 1000, making this change cut the number of
-- comparisons made by heapify() a little, and those made by exhaustive
-- heappop() a lot, in accord with theory.  Here are typical results from 3
-- runs (3 just to demonstrate how small the variance is):
--
-- Compares needed by heapify     Compares needed by 1000 heappops
-- --------------------------     --------------------------------
-- 1837 cut to 1663               14996 cut to 8680
-- 1855 cut to 1659               14966 cut to 8678
-- 1847 cut to 1660               15024 cut to 8703
--
-- Building the heap by using heappush() 1000 times instead required
-- 2198, 2148, and 2219 compares:  heapify() is more efficient, when
-- you can use it.
--
-- The total compares needed by list.sort() on the same lists were 8627,
-- 8627, and 8632 (this should be compared to the sum of heapify() and
-- heappop() compares):  list.sort() is (unsurprisingly!) more efficient
-- for sorting.
def heapsort := fun (x : List αₚ) ↦
  (do
    let mut h := PastaLean.pyList x
    h := PastaLean.runPure (heapify h)
    let mut out := []
    for i in (PastaLean.pyRange (PastaLean.pyLen x)) do
      let _ :=
        Libraries.passta.pyPassInvariant
          (if PastaLean.pyTruthy (is_heap h) then
            if PastaLean.pyTruthy (comparable h) then
              if PastaLean.pyTruthy (is_sorted out) then
                if PastaLean.pyTruthy (perm (out +ₚ h) x) then
                  if PastaLean.pyTruthy (PastaLean.pyLen out == i) then
                    PastaLean.pyAll
                      ((PastaLean.pyRange (PastaLean.pyLen out)).map fun (a : Int) =>
                        PastaLean.pyAll
                          ((PastaLean.pyRange (PastaLean.pyLen h)).map fun (b : Int) => decide (out⦋a⦌ ≤ h⦋b⦌)))
                  else PastaLean.pyLen out == i
                else perm (out +ₚ h) x
              else is_sorted out
            else comparable h
          else is_heap h)
      let p'_unpack_value_1 := PastaLean.runPure (heappop h)
      let p'_unpack_pair_1 := p'_unpack_value_1
      h := Prod.snd p'_unpack_pair_1
      let mut v := Prod.fst p'_unpack_pair_1
      out := PastaLean.pyAppend out v
    return out : Id _)


end Libraries.heapq.Converted

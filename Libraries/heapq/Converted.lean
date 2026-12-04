/-
GENERATED — do not edit. Regenerate with:

    uv run python Libraries/heapq/cpython/regenerate.py

Source: `Libraries/heapq/cpython/heapq_core.py`, the heap algorithm of CPython's `Lib/heapq.py`
copied verbatim — https://github.com/python/cpython/blob/v3.12.3/Lib/heapq.py
-/

import PastaLean.PyAPI
import Std.Tactic.Do

open PastaLean
open Std.Do

set_option linter.all false
set_option mvcgen.warning false

set_option maxHeartbeats 200000

namespace Libraries.heapq.Converted

-- CPython's heap algorithm, copied verbatim from `heapq.py` beside this file (lines 132-314):
-- https://github.com/python/cpython/blob/v3.12.3/Lib/heapq.py
--
-- Not a byte is changed. Only `merge`, `nsmallest`, `nlargest` and the doctest `__main__` are
-- absent -- they are generator/iterator plumbing, which PastaLean cannot translate.
def _siftdown := fun (heap : List PyAny) ↦ fun (startpos : Int) ↦ fun (pos : Int) ↦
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

def heappush := fun (heap : List PyAny) ↦ fun item ↦
  Id.run
    (do
      let mut heap := heap
      /-
      Push item onto heap, maintaining the heap invariant.
      -/
      heap := PastaLean.pyAppend heap item
      heap := _siftdown heap (0 : Int) (PastaLean.pyLen heap -ₚ (1 : Int))
      return heap)

attribute [simp, taste_ingr] heappush

def _siftup := fun (heap : List PyAny) ↦ fun (pos : Int) ↦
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

def heappop := fun (heap : List PyAny) ↦
  Id.run
    (do
      let mut heap := heap
      /-
      Pop the smallest item off the heap, maintaining the heap invariant.
      -/
      let mut lastelt := PastaLean.pyPopValue heap
      heap := PastaLean.pyPopRest heap
      if h_1 : PastaLean.pyTruthy heap then 
        let mut returnitem := heap⦋(0 : Int)⦌
        heap := PastaLean.pySetItem heap (0 : Int) lastelt
        heap := _siftup heap (0 : Int)
        let p'_ret_1 := (returnitem, heap)
        return p'_ret_1
      let p'_ret_1 := (lastelt, heap)
      return p'_ret_1)

attribute [simp, taste_ingr] heappop

def heapreplace := fun (heap : List PyAny) ↦ fun item ↦
  Id.run
    (do
      let mut heap := heap
      /-
      Pop and return the current smallest value, and add the new item.
      
          This is more efficient than heappop() followed by heappush(), and can be
          more appropriate when using a fixed-size heap.  Note that the value
          returned may be larger than item!  That constrains reasonable uses of
          this routine unless written as part of a conditional replacement:
      
              if item > heap[0]:
                  item = heapreplace(heap, item)
          
      -/
      let mut returnitem := heap⦋(0 : Int)⦌
      heap := PastaLean.pySetItem heap (0 : Int) item
      heap := _siftup heap (0 : Int)
      let p'_ret_1 := (returnitem, heap)
      return p'_ret_1)

attribute [simp, taste_ingr] heapreplace

def heappushpop := fun (heap : List PyAny) ↦ fun item ↦
  Id.run
    (do
      let mut heap := heap
      let mut item := item
      /-
      Fast version of a heappush followed by a heappop.
      -/
      if h_1 : PastaLean.pyTruthy heap = true ∧ heap⦋(0 : Int)⦌ < item then 
        let p'_unpack_value_1 := (heap⦋(0 : Int)⦌, item)
        let p'_unpack_pair_1 := p'_unpack_value_1
        item := Prod.fst p'_unpack_pair_1
        heap := PastaLean.pySetItem heap (0 : Int) (Prod.snd p'_unpack_pair_1)
        heap := _siftup heap (0 : Int)
      let p'_ret_1 := (item, heap)
      return p'_ret_1)

attribute [simp, taste_ingr] heappushpop

def heapify := fun (x : List PyAny) ↦
  Id.run
    (do
      let mut x := x
      /-
      Transform list into a heap, in-place, in O(len(x)) time.
      -/
      let mut n : Int := PastaLean.pyLen x
      -- Transform bottom-up.  The largest index there's any point to looking at
      -- is the largest with a child index in-range, so must have 2*i + 1 < n,
      -- or i < (n-1)/2.  If n is even = 2*j, this is (2*j-1)/2 = j-1/2 so
      -- j-1 is the largest, which is n//2 - 1.  If n is odd = 2*j+1, this is
      -- (2*j+1-1)/2 = j so j-1 is the largest, and that's again n//2-1.
      for i in (PastaLean.pyIter (PastaLean.pyReversed (PastaLean.pyRange (PastaLean.pyFloorDiv n (2 : Int)))))do
        x := _siftup x i
      return x)

attribute [simp, taste_ingr] heapify

def _siftdown_max := fun (heap : List PyAny) ↦ fun (startpos : Int) ↦ fun (pos : Int) ↦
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

def _siftup_max := fun (heap : List PyAny) ↦ fun (pos : Int) ↦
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

def _heappop_max := fun (heap : List PyAny) ↦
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

def _heapreplace_max := fun (heap : List PyAny) ↦ fun item ↦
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

def _heapify_max := fun (x : List PyAny) ↦
  Id.run
    (do
      let mut x := x
      /-
      Transform list into a maxheap, in-place, in O(len(x)) time.
      -/
      let mut n : Int := PastaLean.pyLen x
      for i in (PastaLean.pyIter (PastaLean.pyReversed (PastaLean.pyRange (PastaLean.pyFloorDiv n (2 : Int)))))do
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


end Libraries.heapq.Converted


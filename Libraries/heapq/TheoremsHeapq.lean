import Libraries.heapq.proofs.Heapsort

/-!
# What `heapq` is proved to do

`Libraries/heapq/Converted.lean` is PastaLean's translation of CPython's `heapq` (the vendored
source is `cpython/heapq_core.py`). This file is its contract: one theorem per operation, each
bundling everything proved about it — the heap invariant, the multiset, and the length.

The proofs live under `proofs/`: `Basic` (runtime bridges, lengths, returns), `HeapInvariant`
(index vocabulary), `HeapPerm` (permutation), `SiftdownOrder` / `SiftupOrder` / `HeapifyOrder`
(the three mvcgen loop proofs) and `Heapsort` (sortedness of a full drain). Nothing here is
assumed: every theorem below depends only on `propext`, `Classical.choice` and `Quot.sound`.

`Comparable` is a real side condition, not bookkeeping: `PyAny`'s order is partial, because
`PyAny.cmp` is `none` on mismatched tags — exactly Python raising `TypeError` on `1 < "a"`.
-/

set_option linter.all false

namespace Libraries.heapq

open PastaLean
open scoped List

/-- `heapq.heapify(x)` rearranges `x` into a heap. -/
theorem heapify_correct (h : List PyAny) (hc : Comparable h) :
    IsHeap (Converted.heapify h) ∧ Converted.heapify h ~ h ∧
      (Converted.heapify h).length = h.length :=
  ⟨heapify_isHeap hc, heapify_perm h, heapify_length h⟩

/-- `heapq.heappush(h, x)` adds `x` and keeps the heap a heap. -/
theorem heappush_correct (h : List PyAny) (x : PyAny) (hc : Comparable (h ++ [x]))
    (hh : IsHeap h) :
    IsHeap (Converted.heappush h x) ∧ Converted.heappush h x ~ x :: h ∧
      (Converted.heappush h x).length = h.length + 1 :=
  ⟨heappush_isHeap hc hh, heappush_perm h x, heappush_length h x⟩

/-- `heapq.heappop(h)` returns the smallest element and leaves a heap behind. -/
theorem heappop_correct (h : List PyAny) (hc : Comparable h) (hh : IsHeap h) (hne : h ≠ []) :
    IsHeap (Converted.heappop h).2 ∧
      (Converted.heappop h).1 :: (Converted.heappop h).2 ~ h ∧
      (Converted.heappop h).2.length = h.length - 1 ∧
      ∀ i : Nat, 0 < i → i < h.length → (Converted.heappop h).1 ≤ h[i]! :=
  ⟨heappop_isHeap hc hh hne, heappop_perm h hne, heappop_length h hne, heappop_min hh hne⟩

/-- `heapq.heapreplace(h, x)` pops the root and pushes `x` in one pass. -/
theorem heapreplace_correct (h : List PyAny) (x : PyAny)
    (hc : Comparable (pySetItem h 0 x)) (hh : IsHeap h) (hne : 0 < h.length) :
    IsHeap (Converted.heapreplace h x).2 ∧
      (Converted.heapreplace h x).1 :: (Converted.heapreplace h x).2 ~ x :: h ∧
      (Converted.heapreplace h x).2.length = h.length :=
  ⟨heapreplace_isHeap hc hh hne, heapreplace_perm h x hne, heapreplace_length h x hne⟩

/-- `heapq.heappushpop(h, x)`. The heap invariant is not claimed: unlike `heapreplace`, the
`x ≤ h[0]` branch returns `h` untouched, so it inherits whatever `h` already was. -/
theorem heappushpop_correct (h : List PyAny) (x : PyAny) :
    (Converted.heappushpop h x).1 :: (Converted.heappushpop h x).2 ~ x :: h ∧
      (Converted.heappushpop h x).2.length = h.length :=
  ⟨heappushpop_perm h x, heappushpop_length h x⟩

/-- Heapsort: `heapify`, then pop until empty, returns a sorted permutation of the input. -/
theorem heapsort_correct (h : List PyAny) (hc : Comparable h) :
    List.Pairwise (· ≤ ·) (drain h.length (Converted.heapify h)) ∧
      drain h.length (Converted.heapify h) ~ h := by
  have hlen : (Converted.heapify h).length = h.length := heapify_length h
  have hp : Converted.heapify h ~ h := heapify_perm h
  have hc' : Comparable (Converted.heapify h) := comparable_sub hc (fun y hy => hp.mem_iff.mp hy)
  exact ⟨drain_sorted _ _ hc' (heapify_isHeap hc) (by omega),
    (drain_perm _ _ (by omega)).trans hp⟩

end Libraries.heapq

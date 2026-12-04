import Libraries.heapq.proofs.HeapInvariant
import Libraries.heapq.proofs.HeapPerm
import Libraries.heapq.proofs.SiftupOrder
import Libraries.heapq.proofs.HeapifyOrder

/-!
# Heapsort is sorted

`TheoremsHeapq.drain_length` says draining a heap loses nothing. This file is the other half:
what it returns is sorted. Permutation comes from `HeapPerm`, `heappop`'s heap preservation from
`SiftupOrder`; `TheoremsHeapq.heapsort_correct` combines the two halves.

`≤` on `PyAny` is a partial order (`PyAny.cmp` is `none` on incomparable tags, Python's
`TypeError`), so `Comparable` is a side condition throughout and `List.Sorted` is spelled `List.Pairwise`
(this Mathlib no longer has `List.Sorted`).
-/

set_option linter.all false
set_option maxHeartbeats 1000000

namespace Libraries.heapq

open PastaLean

/-! ## Plumbing -/

private theorem exists_getElem!_of_mem {xs : List PyAny} {y : PyAny} (hy : y ∈ xs) :
    ∃ i : Nat, i < xs.length ∧ xs[i]! = y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  exact ⟨i, hi, by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]⟩

private theorem heappop_fst_eq_root {h : List PyAny} (hne : h ≠ []) :
    (Converted.heappop h).1 = h[0]! := by
  have hlen : 0 < h.length := by cases h <;> simp_all
  rw [heappop_fst h hne, getItem_eq_getElem (by norm_num) (by exact_mod_cast hlen)]
  norm_num

/-- What `heappop` leaves behind came out of the heap. -/
theorem heappop_snd_subset {h : List PyAny} (hne : h ≠ []) :
    ∀ y ∈ (Converted.heappop h).2, y ∈ h :=
  fun _ hy => (heappop_perm _ hne).mem_iff.mp (List.mem_cons_of_mem _ hy)

/-! ## The popped element is a minimum, by membership -/

/-- `heappop_min` without the index: the root is `≤` everything still in the heap. -/
theorem heappop_min_mem {h : List PyAny}
    (hc : Comparable h) (hh : IsHeap h) (hne : h ≠ []) :
    ∀ y ∈ (Converted.heappop h).2, (Converted.heappop h).1 ≤ y := by
  intro y hy
  have hyh : y ∈ h := heappop_snd_subset hne y hy
  obtain ⟨i, hi, rfl⟩ := exists_getElem!_of_mem hyh
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [heappop_fst_eq_root hne]
    exact le_refl_of_cmp (hc _ hyh _ hyh)
  · exact heappop_min hh hne i hi0 hi

/-! ## Draining -/

/-- Draining invents nothing: every element it returns was in the heap. -/
theorem mem_drain :
    ∀ (n : Nat) (h : List PyAny), ∀ y ∈ drain n h, y ∈ h := by
  intro n
  induction n with
  | zero => intro h y hy; simp [drain] at hy
  | succ n ih =>
    intro h y hy
    cases h with
    | nil => simp [drain] at hy
    | cons x xs =>
      have hne : (x :: xs) ≠ [] := by simp
      simp only [drain] at hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (heappop_perm _ hne).mem_iff.mp (by simp)
      · exact heappop_snd_subset hne y (ih _ y hy')

/-- Heapsort's output is sorted. -/
theorem drain_sorted :
    ∀ (n : Nat) (h : List PyAny), Comparable h → IsHeap h → h.length ≤ n →
      List.Pairwise (· ≤ ·) (drain n h) := by
  intro n
  induction n with
  | zero => intro h _ _ _; simp [drain]
  | succ n ih =>
    intro h hc hh hn
    cases h with
    | nil => simp [drain]
    | cons x xs =>
      have hne : (x :: xs) ≠ [] := by simp
      have hsub := heappop_snd_subset hne
      have hc2 : Comparable (Converted.heappop (x :: xs)).2 := comparable_sub hc hsub
      have hh2 : IsHeap (Converted.heappop (x :: xs)).2 := heappop_isHeap hc hh hne
      have hlen : (Converted.heappop (x :: xs)).2.length = xs.length := by
        simpa using heappop_length (x :: xs) hne
      have hn' : (Converted.heappop (x :: xs)).2.length ≤ n := by
        simp only [List.length_cons] at hn; omega
      simp only [drain, List.pairwise_cons]
      exact ⟨fun b hb => heappop_min_mem hc hh hne b (mem_drain n _ b hb),
        ih _ hc2 hh2 hn'⟩

end Libraries.heapq

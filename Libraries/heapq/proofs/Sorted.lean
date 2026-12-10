import Libraries.heapq.proofs.HeapifyOrder

/-!
# Sortedness and multiset equality

The vocabulary `heapsort`'s contract needs. `is_sorted` compares ADJACENT entries, which is what
keeps the proofs free of transitivity: appending an upper bound to a sorted list only has to beat
the entry before it. `perm` counts, and counting is decided by `DecidableEq`, so here — unlike the
`≤` side — the bridge runs both ways.
-/

set_option linter.all false

namespace Libraries.heapq

open PastaLean
open scoped PastaLean.Generic List

variable {αₚ : Type} [Ord αₚ] [Inhabited αₚ] [DecidableEq αₚ] [Generic.PyOrd αₚ] [Generic.PyLe αₚ]
  [Generic.LawfulPyOrd αₚ]

/-- `is_sorted` the way the code reads it: adjacent entries are in order. -/
def SortedI (xs : List αₚ) : Prop :=
  ∀ i : Int, 0 ≤ i → i + 1 < xs.length → pyGetItem xs i ≤ pyGetItem xs (i + 1)

theorem sortedI_nil : SortedI ([] : List αₚ) := by intro i _ hi; simp at hi; omega

theorem getItem_append_left {xs ys : List αₚ} {i : Int} (hi0 : 0 ≤ i) (hi : i < xs.length) :
    pyGetItem (xs ++ ys) i = pyGetItem xs i := by
  rw [getItem_eq_getElem hi0 (by simp; omega), getItem_eq_getElem hi0 hi]
  have h1 : i.toNat < xs.length := by omega
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h1]

theorem getItem_append_singleton {xs : List αₚ} {v : αₚ} :
    pyGetItem (xs ++ [v]) (xs.length : Int) = v := by
  rw [getItem_eq_getElem (by positivity) (by simp)]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right]

/-- Appending an upper bound keeps a sorted list sorted. -/
theorem sortedI_append {xs : List αₚ} {v : αₚ} (hs : SortedI xs) (hv : ∀ a ∈ xs, a ≤ v) :
    SortedI (xs ++ [v]) := by
  intro i hi0 hi
  rw [List.length_append, List.length_singleton] at hi
  push_cast at hi
  have hix : i < (xs.length : Int) := by omega
  rw [getItem_append_left hi0 hix]
  rcases lt_or_eq_of_le (show i + 1 ≤ (xs.length : Int) by omega) with hlt | heq
  · rw [getItem_append_left (by omega) hlt]
    exact hs i hi0 hlt
  · rw [heq, getItem_append_singleton]
    exact hv _ (getItem_mem hi0 hix)

end Libraries.heapq

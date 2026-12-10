import Libraries.heapq.proofs.SiftupOrder
import Libraries.heapq.proofs.HeapPerm

/-!
# `heapify` builds a heap

`heapify` sifts every internal node once, bottom up, so mid-loop only the *bottom* of the tree is
ordered. What holds is `IsHeapFrom i` — every edge whose parent index is at least `i` — which the
loop grows downwards from `n // 2`, where it is vacuous, to `0`, where it is the full invariant.
Each turn is one `siftup_isHeapFrom`.
-/

set_option linter.all false
set_option maxHeartbeats 1000000

namespace Libraries.heapq

open PastaLean Std.Do
open scoped PastaLean.Generic

variable {αₚ : Type} [Ord αₚ] [Inhabited αₚ] [Generic.PyOrd αₚ] [Generic.PyLe αₚ]
  [Generic.LawfulPyOrd αₚ]

private theorem pyRange_eq (k : Int) :
    pyRange k = (List.range k.toNat).map (fun i : Nat => (i : Int)) := by
  simp [pyRange, List.range'_eq_map_range, List.map_eq_flatMap]

/-- In `for i in reversed(range(k))`, the index being visited is the number of indices left. -/
private theorem reverse_range_cur {k : Int} {pref suff : List Int} {cur : Int}
    (hsplit : (pyRange k).reverse = pref ++ cur :: suff) :
    cur = (suff.length : Int) ∧ (suff.length : Int) < k := by
  have hr : (pyRange k).length = k.toNat := by simp [pyRange_eq]
  have hlen := congrArg List.length hsplit
  simp only [List.length_reverse, hr, List.length_append, List.length_cons] at hlen
  have hidx : ((pyRange k).reverse)[pref.length]? = some cur := by rw [hsplit]; simp
  rw [List.getElem?_reverse (by rw [hr]; omega), hr, pyRange_eq, List.getElem?_map,
    List.getElem?_range (by omega)] at hidx
  simp only [Option.map_some, Option.some.injEq] at hidx
  omega

theorem heapify_isHeap_spec (h : List αₚ) (hcmp : Comparable h) :
    ⦃⌜True⌝⦄ heapifyM h ⦃⇓ r => ⌜IsHeap r⌝⦄ := by
  have hfd : pyFloorDiv (pyLen h) (2 : Int) = (h.length : Int) / 2 := by
    simp only [pyFloorDiv, PyFloorDiv.floorDiv, pyLen_list]
    norm_num
    exact Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)
  simp only [heapifyM, Converted.heapify, Id.run]
  mvcgen
  invariants
    · ⇓ ⟨c, b⟩ => ⌜List.Perm b h ∧ IsHeapFrom (c.suffix.length : Int) b⌝
  case vc1.step =>
    rename_i pref cur suff hsplit b hb
    obtain ⟨hperm, hinv⟩ := hb
    rw [pyIter_reversed, hfd] at hsplit
    obtain ⟨hcur, hlt⟩ := reverse_range_cur hsplit
    have hblen : b.length = h.length := hperm.length_eq
    have hcurlt : cur < (b.length : Int) := by omega
    refine ⟨(siftup_perm b cur (by omega) hcurlt).trans hperm, ?_⟩
    rw [← hcur]
    refine siftup_isHeapFrom (comparable_sub hcmp fun a ha => hperm.mem_iff.mp ha)
      (by omega) hcurlt fun j hj0 hj hij => hinv j hj0 hj ?_
    simp only [List.length_cons]; push_cast; omega
  case vc2.pre =>
    refine ⟨List.Perm.refl _, isHeapFrom_top ?_⟩
    rw [pyIter_reversed, hfd,
      show ((pyRange ((h.length : Int) / 2)).reverse).length = ((h.length : Int) / 2).toNat from
        by simp [pyRange_eq]]
    omega
  all_goals simp_all [isHeapFrom_zero]

theorem heapify_isHeap {h : List αₚ} (hcmp : Comparable h) : IsHeap (Converted.heapify h) :=
  heapify_isHeap_spec h hcmp trivial

end Libraries.heapq

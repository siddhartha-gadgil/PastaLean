import Libraries.heapq.proofs.HeapInvariant

/-!
# `_siftdown` restores the heap invariant

Starting from a list that is a heap except for a hole at `p`, `_siftdown` returns a heap. Both
callers are covered at once by a floor `lo` on the edges that have to be in order:

* `heappush` needs `lo = 0`, the full invariant, and pays for it with the hypothesis that the
  hole's own parent already fits under it;
* `heapify` needs `lo = s`, the subtrees rooted at `s` and above, and gets that hypothesis for
  free because `par s < s` puts the edge into `s` outside the claim.
-/

set_option linter.all false
set_option maxHeartbeats 1000000

namespace Libraries.heapq

open PastaLean Std.Do
open scoped PastaLean.Generic

variable {αₚ : Type} [Ord αₚ] [Inhabited αₚ] [Generic.PyOrd αₚ] [Generic.PyLe αₚ]
  [Generic.LawfulPyOrd αₚ]

/-- Appending past the end does not move the slots already there. -/
theorem getItem_append_lt {xs : List αₚ} {x : αₚ} {j : Int}
    (hj0 : 0 ≤ j) (hj1 : j < xs.length) : pyGetItem (xs ++ [x]) j = pyGetItem xs j := by
  have hlt : j.toNat < xs.length := by omega
  rw [getItem_eq_getElem hj0 (by simp; omega), getItem_eq_getElem hj0 hj1,
    List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_left hlt]

/-- The `_siftdown` loop invariant: every edge with parent index `≥ lo` is in order except the
ones touching the hole `pos`, the sifted item fits under the hole, and so does the hole's parent.
The last conjunct is what survives when the loop stops at `s`. -/
private def DInv (h : List αₚ) (newitem : αₚ) (lo s : Int)
    (heap : List αₚ) (pos : Int) : Prop :=
  heap.length = h.length ∧
  (∀ x ∈ heap, x ∈ h) ∧
  0 ≤ pos ∧ pos < h.length ∧ Descends s pos ∧
  (∀ i : Int, 0 < i → i < h.length → i ≠ pos → lo ≤ par i →
      pyGetItem heap (par i) ≤ pyGetItem heap i) ∧
  (∀ c : Int, 0 ≤ c → c < h.length → par c = pos → newitem ≤ pyGetItem heap c) ∧
  (lo ≤ par pos → ∀ c : Int, 0 ≤ c → c < h.length → par c = pos →
      pyGetItem heap (par pos) ≤ pyGetItem heap c) ∧
  (lo ≤ par s → pyGetItem heap (par s) ≤ newitem)

private theorem siftdownF_spec {h : List αₚ} {lo s p : Int}
    (hcmp : Comparable h)
    (hlo : 0 ≤ lo) (hlos : lo ≤ s) (hp0 : 0 ≤ p) (hp : p < h.length)
    (hd : Descends s p)
    (hleaf : (h.length : Int) ≤ 2 * p + 1)
    (hexc : ∀ i : Int, 0 < i → i < h.length → i ≠ p → lo ≤ par i →
              pyGetItem h (par i) ≤ pyGetItem h i)
    (hfit : lo ≤ par s → pyGetItem h (par s) ≤ pyGetItem h p) :
    ⦃⌜True⌝⦄ siftdownM h s p ⦃⇓ r => ⌜IsHeapFrom lo r⌝⦄ := by
  have hs : 0 ≤ s := le_trans hlo hlos
  simp only [siftdownM, Converted._siftdown, Id.run]
  mvcgen
  invariants
    · fun (b : List αₚ × Int) => (⟨b.snd.toNat⟩ : ULift Nat)
    · ⇓ st => ⌜Sum.elim
        (fun (b : List αₚ × Int) => DInv h (pyGetItem h p) lo s b.fst b.snd)
        (fun (b : List αₚ × Int) => DInv h (pyGetItem h p) lo s b.fst b.snd ∧
          (lo ≤ par b.snd → pyGetItem b.fst (par b.snd) ≤ pyGetItem h p)) st⌝
  case vc4.pre =>
    simp only [Sum.elim]
    refine ⟨rfl, fun x hx => hx, hp0, hp, hd, hexc, ?_, fun _ => ?_, hfit⟩ <;>
      intro c hc0 hcn hcp <;> rw [par_eq_iff hp0 hc0] at hcp <;> omega
  case vc3.step.isFalse =>
    -- The loop stopped: `pos` has walked all the way up to `s`.
    rename_i b mb hngt hinv
    obtain ⟨heap, pos⟩ := b
    simp only [Sum.elim] at hinv ⊢
    dsimp only at hngt hinv ⊢
    obtain ⟨hmb, hI⟩ := hinv
    refine ⟨hI, ?_⟩
    have hps : pos = s := le_antisymm (by omega) (Descends.le hs hI.2.2.2.2.1)
    rw [hps]
    exact hI.2.2.2.2.2.2.2.2
  case vc2.step.isTrue.isFalse =>
    -- `newitem < parent` failed, so the two compare the other way: the hole is where it belongs.
    rename_i b mb hgt hnlt hinv
    obtain ⟨heap, pos⟩ := b
    simp only [Sum.elim] at hinv ⊢
    dsimp only at hgt hnlt hinv ⊢
    rw [shift_eq_par] at hnlt
    obtain ⟨hmb, hI⟩ := hinv
    refine ⟨hI, fun _ => ?_⟩
    obtain ⟨hlen, hsub, hpos0, hposn, -⟩ := hI
    have hpp0 : 0 ≤ par pos := par_nonneg (by omega)
    have hpplt : par pos < pos := par_lt (by omega)
    exact not_lt_le (hcmp _ (getItem_mem hp0 hp) _ (hsub _ (getItem_mem hpp0 (by omega)))) hnlt
  case vc5.post.success =>
    -- Dropping `newitem` into the hole.
    rename_i r hinv
    obtain ⟨heap, pos⟩ := r
    simp only [Sum.elim] at hinv
    dsimp only at hinv ⊢
    obtain ⟨⟨hlen, hsub, hpos0, hposn, hdes, hord, hfit4, -, -⟩, hbreak⟩ := hinv
    have hrwne : ∀ j : Int, 0 ≤ j → j < (h.length : Int) → j ≠ pos →
        pyGetItem (pySetItem heap pos (pyGetItem h p)) j = pyGetItem heap j := fun j hj0 hj1 hjne =>
      get_set_ne hpos0 (by omega) hj0 (by omega) _ hjne
    have hrweq : pyGetItem (pySetItem heap pos (pyGetItem h p)) pos = pyGetItem h p :=
      get_set_eq hpos0 (by omega) _
    have hlen' : (pySetItem heap pos (pyGetItem h p)).length = heap.length :=
      length_setItem hpos0 (by omega) _
    intro i hi0 hin hple
    rw [hlen'] at hin
    have hpl : par i < i := par_lt hi0
    by_cases hipos : i = pos
    · subst hipos
      rw [hrweq, hrwne (par i) (par_nonneg hi0) (by omega) (by omega)]
      exact hbreak hple
    · by_cases hci : par i = pos
      · rw [hci, hrweq, hrwne i (by omega) (by omega) hipos]
        exact hfit4 i (by omega) (by omega) hci
      · rw [hrwne (par i) (par_nonneg hi0) (by omega) hci, hrwne i (by omega) (by omega) hipos]
        exact hord i hi0 (by omega) hipos hple
  case vc1.step.isTrue.isTrue =>
    -- The parent loses: it moves down into the hole, and the hole moves up to it.
    rename_i b mb hgt hlt hinv
    obtain ⟨heap, pos⟩ := b
    simp only [Sum.elim] at hinv ⊢
    dsimp only at hgt hlt hinv ⊢
    rw [shift_eq_par] at hlt ⊢
    obtain ⟨hmb, hlen, hsub, hpos0, hposn, hdes, hord, hfit4, hfit5, hfit6⟩ := hinv
    have hpp0 : 0 ≤ par pos := par_nonneg (by omega)
    have hpplt : par pos < pos := par_lt (by omega)
    -- `Descends` is what forbids stepping over `s`: past `s`, the parent is still `≥ s ≥ lo`.
    have hsp : lo ≤ par pos := le_trans hlos (Descends.le hs (Descends.step hgt hdes))
    have hrwne : ∀ j : Int, 0 ≤ j → j < (h.length : Int) → j ≠ pos →
        pyGetItem (pySetItem heap pos (pyGetItem heap (par pos))) j = pyGetItem heap j :=
      fun j hj0 hj1 hjne => get_set_ne hpos0 (by omega) hj0 (by omega) _ hjne
    have hrweq : pyGetItem (pySetItem heap pos (pyGetItem heap (par pos))) pos
        = pyGetItem heap (par pos) := get_set_eq hpos0 (by omega) _
    have hmp : pyGetItem heap (par pos) ∈ h := hsub _ (getItem_mem hpp0 (by omega))
    refine ⟨(par pos).toNat, rfl, by have : mb = pos.toNat := congrArg ULift.down hmb; omega, ?_⟩
    refine ⟨by rw [length_setItem hpos0 (by omega)]; exact hlen, ?_, hpp0, by omega,
      Descends.step (by omega) hdes, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_setItem hpos0 (by omega) hx with hx' | hx'
      · exact hsub _ hx'
      · exact hx' ▸ hmp
    · intro i hi0 hin hine hple
      have hpl : par i < i := par_lt hi0
      by_cases hipos : i = pos
      · subst hipos
        rw [hrweq, hrwne (par i) hpp0 (by omega) (by omega)]
        exact le_refl_of_cmp (hcmp _ hmp _ hmp)
      · by_cases hci : par i = pos
        · rw [hci, hrweq, hrwne i (by omega) hin hipos]
          exact hfit5 hsp i (by omega) hin hci
        · rw [hrwne (par i) (par_nonneg hi0) (by omega) hci, hrwne i (by omega) hin hipos]
          exact hord i hi0 hin hipos hple
    · intro c hc0 hcn hcp
      have hc1 : 0 < c := by rw [par_eq_iff hpp0 hc0] at hcp; omega
      by_cases hcpos : c = pos
      · rw [hcpos, hrweq]; exact lt_le hlt
      · rw [hrwne c hc0 hcn hcpos]
        have hch := hord c hc1 hcn hcpos (by rw [hcp]; exact hsp)
        rw [hcp] at hch
        exact ble_trans (lt_le hlt) hch
    · intro hspp c hc0 hcn hcp
      have hpp1 : 0 < par pos := by unfold par at hspp ⊢; omega
      have hppplt : par (par pos) < par pos := par_lt hpp1
      rw [hrwne (par (par pos)) (par_nonneg hpp1) (by omega) (by omega)]
      have hbase : pyGetItem heap (par (par pos)) ≤ pyGetItem heap (par pos) :=
        hord (par pos) hpp1 (by omega) (by omega) hspp
      have hc1 : 0 < c := by rw [par_eq_iff hpp0 hc0] at hcp; omega
      by_cases hcpos : c = pos
      · rw [hcpos, hrweq]; exact hbase
      · rw [hrwne c hc0 hcn hcpos]
        have hch := hord c hc1 hcn hcpos (by rw [hcp]; omega)
        rw [hcp] at hch
        exact ble_trans hbase hch
    · intro hps
      have hpslt : par s < s := par_lt' hs
      rw [hrwne (par s) (by omega) (by omega) (by omega)]
      exact hfit6 hps

/-- `_siftdown` orders every edge with parent index `≥ lo`, given that it already held everywhere
but at the hole `p`. -/
theorem siftdown_isHeapFrom {h : List αₚ} {lo s p : Int}
    (hcmp : Comparable h)
    (hlo : 0 ≤ lo) (hlos : lo ≤ s) (hp0 : 0 ≤ p) (hp : p < h.length)
    (hd : Descends s p)
    (hleaf : (h.length : Int) ≤ 2 * p + 1)
    (hexc : ∀ i : Int, 0 < i → i < h.length → i ≠ p → lo ≤ par i →
              pyGetItem h (par i) ≤ pyGetItem h i)
    (hfit : lo ≤ par s → pyGetItem h (par s) ≤ pyGetItem h p) :
    IsHeapFrom lo (Converted._siftdown h s p) :=
  siftdownF_spec hcmp hlo hlos hp0 hp hd hleaf hexc hfit trivial

/-- `heappush` keeps the heap a heap. -/
theorem heappush_isHeap {h : List αₚ} {x : αₚ}
    (hcmp : Comparable (h ++ [x])) (hh : IsHeap h) :
    IsHeap (Converted.heappush h x) := by
  have hL : ((h ++ [x]).length : Int) = (h.length : Int) + 1 := by simp
  have key : IsHeapFrom 0 (Converted._siftdown (h ++ [x]) 0 (((h ++ [x]).length : Int) - 1)) := by
    refine siftdown_isHeapFrom hcmp le_rfl le_rfl (by omega) (by omega)
      (descends_zero (by omega)) (by omega) ?_ (by simp [par])
    intro i hi0 hin hine _
    have hpl : par i < i := par_lt hi0
    have hi : i < (h.length : Int) := by omega
    rw [getItem_append_lt (by omega) hi, getItem_append_lt (par_nonneg hi0) (by omega)]
    exact hh i hi0 hi
  rw [isHeapFrom_zero] at key
  show IsHeap (Converted._siftdown (pyAppend h x) 0 (pyLen (pyAppend h x) -ₚ (1 : Int)))
  rw [pyAppend_eq, pySub_int, pyLen_list]
  exact key

end Libraries.heapq

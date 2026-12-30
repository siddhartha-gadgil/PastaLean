import Libraries.heapq.proofs.SiftdownOrder

/-!
# `_siftup` restores the heap order

`_siftup` walks a hole down the tree, always swapping in the smaller child, then drops the
displaced element into the leaf it reaches and lets `_siftdown` float it back up. The loop
invariant below is "every edge with parent index `≥ lo` holds except the two kinds that touch the
hole", plus enough about the hole's own parent to refill it afterwards.

As in `SiftdownOrder`, the floor `lo` covers both callers: `heappop`/`heapreplace` take `lo = 0`
and the full invariant, `heapify` takes `lo = p` and only the subtrees rooted at `p` and above.
The final `_siftdown` step comes from `siftdown_isHeapFrom`.
-/

set_option linter.all false
set_option maxHeartbeats 1000000

namespace Libraries.heapq

open PastaLean Std.Do
open scoped PastaLean.Generic

variable {αₚ : Type} [Ord αₚ] [Inhabited αₚ] [Generic.PyOrd αₚ] [Generic.PyLe αₚ]
  [Generic.LawfulPyOrd αₚ]

/-- State of the `_siftup` loop: `heap` is the array, `pos` the hole, `cp` the hole's left child.
Every edge with parent index `≥ lo` holds except the ones touching `pos`; the last conjunct says
the hole's parent already fits below the hole's children, which is what lets the hole be refilled. -/
private def SUInv (h : List αₚ) (lo p cp : Int) (heap : List αₚ) (pos : Int) : Prop :=
  heap.length = h.length ∧
  (∀ a ∈ heap, a ∈ h) ∧
  0 ≤ pos ∧ pos < (h.length : Int) ∧ p ≤ pos ∧ Descends p pos ∧
  cp = 2 * pos + 1 ∧
  (∀ i : Int, 0 < i → i < (h.length : Int) → i ≠ pos → par i ≠ pos → lo ≤ par i →
      pyGetItem heap (par i) ≤ pyGetItem heap i) ∧
  (lo ≤ par pos → ∀ c : Int, 0 ≤ c → c < (h.length : Int) → par c = pos →
      pyGetItem heap (par pos) ≤ pyGetItem heap c) ∧
  (lo ≤ par p → pyGetItem heap (par p) ≤ pyGetItem h p)

/-- The same, once the hole has reached a leaf (`cp` is out of range). -/
private def SUDone (h : List αₚ) (lo p : Int) (heap : List αₚ) (pos : Int) : Prop :=
  heap.length = h.length ∧
  (∀ a ∈ heap, a ∈ h) ∧
  0 ≤ pos ∧ pos < (h.length : Int) ∧ p ≤ pos ∧ Descends p pos ∧
  (h.length : Int) ≤ 2 * pos + 1 ∧
  (∀ i : Int, 0 < i → i < (h.length : Int) → i ≠ pos → par i ≠ pos → lo ≤ par i →
      pyGetItem heap (par i) ≤ pyGetItem heap i) ∧
  (lo ≤ par p → pyGetItem heap (par p) ≤ pyGetItem h p)

/-- One turn of the loop: the hole moves from `pos` down to the smaller child `ch`. -/
private theorem su_step {h : List αₚ} {lo p cp : Int} {heap : List αₚ} {pos ch : Int}
    (hlo : 0 ≤ lo) (hinv : SUInv h lo p cp heap pos) (hch : ch = cp ∨ ch = cp + 1)
    (hchlt : ch < (h.length : Int))
    (hmin : ∀ sib : Int, (sib = 2 * pos + 1 ∨ sib = 2 * pos + 2) → sib ≠ ch →
      sib < (h.length : Int) → pyGetItem heap ch ≤ pyGetItem heap sib) :
    SUInv h lo p (2 * ch + 1) (pySetItem heap pos (pyGetItem heap ch)) ch := by
  obtain ⟨hlen, hsub, hpos0, hposlt, hple, hdes, hcp, hE, hF, hG⟩ := hinv
  have hposlen : pos < (heap.length : Int) := by omega
  have hch0 : 0 ≤ ch := by omega
  have hchlen : ch < (heap.length : Int) := by omega
  have hparch : par ch = pos := by unfold par; omega
  have hvmem : pyGetItem heap ch ∈ heap := getItem_mem hch0 hchlen
  refine ⟨by rw [length_setItem hpos0 hposlen]; exact hlen, ?_, hch0, hchlt, by omega,
    descends_of_par hdes hparch, rfl, ?_, ?_, ?_⟩
  · intro a ha
    rcases mem_setItem hpos0 hposlen ha with h1 | h1
    · exact hsub a h1
    · exact hsub _ (h1 ▸ hvmem)
  · intro i hi0 hin hich hpch hpi
    have hpilt : par i < i := par_lt hi0
    rw [getItem_setItem hpos0 hposlen (par_nonneg hi0) (by omega) _,
        getItem_setItem hpos0 hposlen (by omega) (by omega) _]
    split_ifs with h1 h2 h2
    · exfalso; unfold par at h1 h2; omega
    · exact hmin i (by rw [← par_eq_iff hpos0 (by omega)]; exact h1) hich hin
    · rw [h2]; exact hF (h2 ▸ hpi) ch hch0 hchlt hparch
    · exact hE i hi0 hin h2 h1 hpi
  · intro _ c hc0 hcn hpc
    have hcch : ch < c := by unfold par at hpc; omega
    rw [hparch, getItem_setItem hpos0 hposlen hpos0 hposlen _,
        getItem_setItem hpos0 hposlen hc0 (by omega) _, ite_eq_left rfl, ite_eq_right (by omega)]
    have := hE c (by omega) hcn (by omega) (by rw [hpc]; omega) (by rw [hpc]; omega)
    rwa [hpc] at this
  · intro hlp
    have hpp0 : 0 ≤ par p := by omega
    have hpplt : par p < p := by unfold par at hpp0 ⊢; omega
    rw [getItem_setItem hpos0 hposlen hpp0 (by omega) _, ite_eq_right (by omega)]
    exact hG hlp

/-- Refilling the leaf and handing the result to `_siftdown`. -/
private theorem su_exit {h : List αₚ} {lo p : Int} {heap : List αₚ} {pos : Int}
    (hcmp : Comparable h) (hlo : 0 ≤ lo) (hlop : lo ≤ p) (hd : SUDone h lo p heap pos) :
    IsHeapFrom lo (Converted._siftdown (pySetItem heap pos (pyGetItem h p)) p pos) := by
  obtain ⟨hlen, hsub, hpos0, hposlt, hple, hdes, hleaf, hE, hG⟩ := hd
  have hp0 : 0 ≤ p := le_trans hlo hlop
  have hposlen : pos < (heap.length : Int) := by omega
  have hnew : pyGetItem h p ∈ h := getItem_mem hp0 (by omega)
  have hlen' : (pySetItem heap pos (pyGetItem h p)).length = heap.length :=
    length_setItem hpos0 hposlen _
  refine siftdown_isHeapFrom (h := pySetItem heap pos (pyGetItem h p)) (lo := lo) (s := p)
    (p := pos) ?_ hlo hlop hpos0 (by omega) hdes (by omega) ?_ ?_
  · refine comparable_sub hcmp fun a ha => ?_
    rcases mem_setItem hpos0 hposlen ha with h1 | h1
    · exact hsub a h1
    · exact h1 ▸ hnew
  · intro i hi0 hin hich hpi
    have hpilt : par i < i := par_lt hi0
    have hpcpos : par i ≠ pos := fun hc => by
      rcases (par_eq_iff hpos0 (by omega)).mp hc with h1 | h1 <;> omega
    rw [getItem_setItem hpos0 hposlen (par_nonneg hi0) (by omega) _,
        getItem_setItem hpos0 hposlen (by omega) (by omega) _, ite_eq_right hpcpos, ite_eq_right hich]
    exact hE i hi0 (by omega) hich hpcpos hpi
  · intro hlp
    have hpplt : par p < p := par_lt' hp0
    rw [getItem_setItem hpos0 hposlen (by omega) (by omega) _,
        getItem_setItem hpos0 hposlen hpos0 hposlen _, ite_eq_right (by omega), ite_eq_left rfl]
    exact hG hlp

private theorem siftupF_spec (h : List αₚ) (lo p : Int) :
    ⦃⌜Comparable h ∧ 0 ≤ lo ∧ lo ≤ p ∧ p < (h.length : Int) ∧
       (∀ i : Int, 0 < i → i < (h.length : Int) → i ≠ p → par i ≠ p → lo ≤ par i →
         pyGetItem h (par i) ≤ pyGetItem h i) ∧
       (lo ≤ par p → ∀ c : Int, 0 ≤ c → c < (h.length : Int) → par c = p →
         pyGetItem h (par p) ≤ pyGetItem h c) ∧
       (lo ≤ par p → pyGetItem h (par p) ≤ pyGetItem h p)⌝⦄
    siftupM h p ⦃⇓ r => ⌜IsHeapFrom lo r⌝⦄ := by
  simp only [siftupM, Converted._siftup, Id.run]
  mvcgen
  invariants
    · fun (b : List αₚ × Int × Int) =>
        (⟨((h.length : Int) - b.snd.snd).toNat⟩ : ULift Nat)
    · ⇓ st => ⌜Sum.elim
        (fun (b : List αₚ × Int × Int) => SUInv h lo p b.snd.snd b.fst b.snd.fst)
        (fun (b : List αₚ × Int × Int) => SUDone h lo p b.fst b.snd.fst) st⌝
  case vc1.step.isTrue.isTrue =>
    -- The right child is in range and is the smaller one.
    rename_i hpre b mb hg hc hinv
    obtain ⟨heap, pos, cp⟩ := b
    have hcmp := hpre.1
    simp only [Sum.elim, WhileVariant.eval, SVal.evalsTo_nil, pyLen_list, pyAdd_int,
      pyMul_int] at hg hc hinv ⊢
    obtain ⟨hmb, hI⟩ := hinv
    obtain ⟨hlen, hsub, hpos0, hposlt, -, -, hcpeq, -, -, -⟩ := id hI
    have hmb' : mb = ((h.length : Int) - cp).toNat := congrArg ULift.down hmb
    refine ⟨_, rfl, by omega, su_step hpre.2.1 hI (Or.inr rfl) hc.1 ?_⟩
    intro sib hsib hne hsn
    have : sib = cp := by rcases hsib with h1 | h1 <;> omega
    subst this
    exact not_lt_le (comparable_sub hcmp hsub _ (getItem_mem (by omega) (by omega)) _
      (getItem_mem (by omega) (by omega))) hc.2
  case vc2.step.isTrue.isFalse =>
    -- The left child wins, either on value or because the right child is past the end.
    rename_i hpre b mb hg hc hinv
    obtain ⟨heap, pos, cp⟩ := b
    simp only [Sum.elim, WhileVariant.eval, SVal.evalsTo_nil, pyLen_list, pyAdd_int,
      pyMul_int] at hg hc hinv ⊢
    obtain ⟨hmb, hI⟩ := hinv
    obtain ⟨hlen, hsub, hpos0, hposlt, -, -, hcpeq, -, -, -⟩ := id hI
    have hmb' : mb = ((h.length : Int) - cp).toNat := congrArg ULift.down hmb
    refine ⟨_, rfl, by omega, su_step hpre.2.1 hI (Or.inl rfl) hg ?_⟩
    intro sib hsib hne hsn
    have : sib = cp + 1 := by rcases hsib with h1 | h1 <;> omega
    subst this
    exact lt_le (by by_contra hcon; exact hc ⟨hsn, hcon⟩)
  case vc3.step.isFalse =>
    -- The guard failed: `pos` has no child in range, so it is a leaf.
    rename_i hpre b mb hg hinv
    obtain ⟨heap, pos, cp⟩ := b
    simp only [Sum.elim, pyLen_list] at hg hinv ⊢
    obtain ⟨hlen, hsub, hpos0, hposlt, hple, hdes, hcp, hE, -, hG⟩ := hinv.2
    exact ⟨hlen, hsub, hpos0, hposlt, hple, hdes, by omega, hE, hG⟩
  case vc4.pre =>
    rename_i hpre
    obtain ⟨hcmp, hlo, hlop, hp, hexc, hgfit, hfit⟩ := hpre
    simp only [Sum.elim, pyAdd_int, pyMul_int]
    exact ⟨rfl, fun _ ha => ha, by omega, hp, le_refl _, Descends.refl _, rfl, hexc, hgfit, hfit⟩
  case vc5.post.success =>
    rename_i hpre r hinv
    obtain ⟨heap, pos, cp⟩ := r
    obtain ⟨hcmp, hlo, hlop, -, -, -, -⟩ := hpre
    simp only [Sum.elim] at hinv
    exact su_exit hcmp hlo hlop hinv

/-- `_siftup h p` orders every edge with parent index `≥ lo`, given that those edges already held
except where they touch the hole `p`, and that `p`'s own parent fits below `p` and its children. -/
theorem siftup_isHeapFrom' {h : List αₚ} {lo p : Int}
    (hcmp : Comparable h) (hlo : 0 ≤ lo) (hlop : lo ≤ p) (hp : p < h.length)
    (hexc : ∀ i : Int, 0 < i → i < h.length → i ≠ p → par i ≠ p → lo ≤ par i →
              pyGetItem h (par i) ≤ pyGetItem h i)
    (hgfit : lo ≤ par p → ∀ c : Int, 0 ≤ c → c < h.length → par c = p →
              pyGetItem h (par p) ≤ pyGetItem h c)
    (hfit : lo ≤ par p → pyGetItem h (par p) ≤ pyGetItem h p) :
    IsHeapFrom lo (Converted._siftup h p) :=
  siftupF_spec h lo p ⟨hcmp, hlo, hlop, hp, hexc, hgfit, hfit⟩

/-- `_siftup h p` orders the subtrees rooted at `p` and above, given that those rooted strictly
below it are already in order. This is the step `heapify` takes: at `lo = p` the edge into `p` is
outside the claim, so nothing has to be known about `p`'s parent. -/
theorem siftup_isHeapFrom {h : List αₚ} {p : Int} (hcmp : Comparable h)
    (hp0 : 0 ≤ p) (hp : p < h.length) (hrest : IsHeapFrom (p + 1) h) :
    IsHeapFrom p (Converted._siftup h p) :=
  siftup_isHeapFrom' hcmp hp0 (le_refl _) hp
    (fun i hi0 hin _ hpne hple => hrest i hi0 hin (by omega))
    (fun hc => absurd hc (by have := par_lt' hp0; omega))
    (fun hc => absurd hc (by have := par_lt' hp0; omega))

/-! ## `heapreplace` and `heappop`

Both drop a new value into slot 0 and sift it down, so both reduce to `setRoot_isHeap`. -/

/-- The common step: slot 0 of a heap is overwritten and sifted back down. Only the two edges out
of the root are in doubt, and the root has no parent, so the last two hypotheses are vacuous. -/
private theorem setRoot_isHeap {d : List αₚ} {v : αₚ} (hh : IsHeap d) (hne : 0 < (d.length : Int))
    (hcmp : Comparable (pySetItem d 0 v)) : IsHeap (Converted._siftup (pySetItem d 0 v) 0) := by
  rw [← isHeapFrom_zero]
  refine siftup_isHeapFrom' hcmp le_rfl le_rfl
    (by rw [length_setItem (by norm_num) hne]; exact hne) ?_
    (fun hc => absurd hc (by unfold par; omega)) (fun hc => absurd hc (by unfold par; omega))
  intro i hi0 hin hi hpi _
  have hpilt : par i < i := par_lt hi0
  rw [length_setItem (by norm_num) hne] at hin
  rw [getItem_setItem (by norm_num) hne (par_nonneg hi0) (by omega) v,
      getItem_setItem (by norm_num) hne (by omega) hin v, ite_eq_right hpi, ite_eq_right hi]
  exact hh i hi0 hin

theorem heapreplace_isHeap {h : List αₚ} {x : αₚ}
    (hcmp : Comparable (pySetItem h 0 x)) (hh : IsHeap h) (hne : 0 < h.length) :
    IsHeap (Converted.heapreplace h x).2 := by
  exact setRoot_isHeap hh (by exact_mod_cast hne) hcmp

theorem heappop_isHeap {h : List αₚ}
    (hcmp : Comparable h) (hh : IsHeap h) (hne : h ≠ []) :
    IsHeap (Converted.heappop h).2 := by
  have hlen : 0 < h.length := by cases h <;> simp_all
  simp only [Converted.heappop, Id.run]
  by_cases hT : pyTruthy (pyPopRest h) = true
  · rw [dif_pos hT]
    set d := pyPopRest h with hd
    have hdl : d = h.dropLast := popRest_eq h
    have hdne : (0 : Int) < (d.length : Int) := by
      cases hdd : d
      · exact absurd hdd ((pyTruthy_list _).mp hT)
      · simp [hdd]
    have hsub : ∀ a ∈ d, a ∈ h := by rw [hdl]; exact fun a ha => List.dropLast_subset _ ha
    have hlast : pyPopValue h ∈ h := by
      rw [popValue_getItem hlen]; exact getItem_mem (by omega) (by omega)
    have hdheap : IsHeap d := hdl ▸ isHeap_dropLast hh
    show IsHeap (Converted._siftup (pySetItem d (0 : Int) (pyPopValue h)) 0)
    refine setRoot_isHeap hdheap hdne (comparable_sub hcmp fun a ha => ?_)
    rcases mem_setItem (by norm_num) hdne ha with h1 | h1
    · exact hsub a h1
    · exact h1 ▸ hlast
  · rw [dif_neg hT]
    show IsHeap (pyPopRest h)
    rw [show pyPopRest h = [] from by by_contra hc; exact hT ((pyTruthy_list _).mpr hc)]
    exact isHeap_nil

end Libraries.heapq

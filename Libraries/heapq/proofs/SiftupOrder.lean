import Libraries.heapq.proofs.SiftdownOrder

/-!
# `_siftup` restores the heap order

`_siftup` walks a hole down the tree, always swapping in the smaller child, then drops the
displaced element into the leaf it reaches and lets `_siftdown` float it back up.  The loop
invariant below is "every parent/child edge holds except the two kinds that touch the hole",
plus enough information about the hole's own parent to refill it afterwards.

The final `_siftdown` step comes from `SiftdownOrder.siftdown_isHeapI`.
-/

set_option linter.all false
set_option mvcgen.warning false
set_option maxHeartbeats 1000000

namespace Libraries.heapq

open PastaLean Std.Do

/-! ## Small helpers -/

private theorem mem_setItem {xs : List PyAny} {i : Int} (h0 : 0 ≤ i) (h1 : i < xs.length)
    {v b : PyAny} (hb : b ∈ pySetItem xs i v) : b ∈ xs ∨ b = v := by
  rw [setItem_eq_set h0 h1] at hb
  exact List.mem_or_eq_of_mem_set hb

private theorem descends_of_par {s pos c : Int} (hd : Descends s pos) (hc : par c = pos) :
    Descends s c := by
  obtain ⟨k, hk⟩ := hd
  exact ⟨k + 1, by rw [Function.iterate_succ_apply, hc]; exact hk⟩

/-! ## The loop invariant -/

/-- State of the `_siftup` loop: `heap` is the array, `pos` the hole, `cp` the hole's left child.
Every edge of the tree holds except the ones touching `pos`; the ninth conjunct says the hole's
parent already fits below the hole's children, which is what lets the hole be refilled. -/
private def SUInv (h : List PyAny) (p cp : Int) (heap : List PyAny) (pos : Int) : Prop :=
  heap.length = h.length ∧
  (∀ a ∈ heap, a ∈ h) ∧
  0 ≤ pos ∧ pos < (h.length : Int) ∧ p ≤ pos ∧ Descends p pos ∧
  cp = 2 * pos + 1 ∧
  (∀ i : Int, 0 < i → i < (h.length : Int) → i ≠ pos → par i ≠ pos →
      pyGetItem heap (par i) ≤ pyGetItem heap i) ∧
  (0 < pos → ∀ c : Int, 0 ≤ c → c < (h.length : Int) → par c = pos →
      pyGetItem heap (par pos) ≤ pyGetItem heap c) ∧
  (0 < p → pyGetItem heap (par p) ≤ pyGetItem h p)

/-- The same, once the hole has reached a leaf (`cp` is out of range). -/
private def SUDone (h : List PyAny) (p : Int) (heap : List PyAny) (pos : Int) : Prop :=
  heap.length = h.length ∧
  (∀ a ∈ heap, a ∈ h) ∧
  0 ≤ pos ∧ pos < (h.length : Int) ∧ p ≤ pos ∧ Descends p pos ∧
  (h.length : Int) ≤ 2 * pos + 1 ∧
  (∀ i : Int, 0 < i → i < (h.length : Int) → i ≠ pos → par i ≠ pos →
      pyGetItem heap (par i) ≤ pyGetItem heap i) ∧
  (0 < p → pyGetItem heap (par p) ≤ pyGetItem h p)

private theorem su_init {h : List PyAny} {p : Int} (hp0 : 0 ≤ p) (hp : p < (h.length : Int))
    (hexc : ∀ i : Int, 0 < i → i < (h.length : Int) → i ≠ p → par i ≠ p →
      pyGetItem h (par i) ≤ pyGetItem h i)
    (hgfit : 0 < p → ∀ c : Int, 0 ≤ c → c < (h.length : Int) → par c = p →
      pyGetItem h (par p) ≤ pyGetItem h c)
    (hfit : 0 < p → pyGetItem h (par p) ≤ pyGetItem h p) :
    SUInv h p (2 * p + 1) h p :=
  ⟨rfl, fun _ ha => ha, hp0, hp, le_refl _, Descends.refl _, rfl, hexc, hgfit, hfit⟩

/-- One turn of the loop: the hole moves from `pos` down to the smaller child `ch`. -/
private theorem su_step {h : List PyAny} {p cp : Int} {heap : List PyAny} {pos ch : Int}
    (hinv : SUInv h p cp heap pos) (hch : ch = cp ∨ ch = cp + 1)
    (hchlt : ch < (h.length : Int))
    (hmin : ∀ sib : Int, (sib = 2 * pos + 1 ∨ sib = 2 * pos + 2) → sib ≠ ch →
      sib < (h.length : Int) → pyGetItem heap ch ≤ pyGetItem heap sib) :
    SUInv h p (2 * ch + 1) (pySetItem heap pos (pyGetItem heap ch)) ch := by
  obtain ⟨hlen, hsub, hpos0, hposlt, hple, hdes, hcp, hE, hF, hG⟩ := hinv
  have hposlen : pos < (heap.length : Int) := by omega
  have hch0 : 0 ≤ ch := by omega
  have hchlen : ch < (heap.length : Int) := by omega
  have hposch : pos < ch := by omega
  have hparch : par ch = pos := by unfold par; omega
  have hvmem : pyGetItem heap ch ∈ heap := getItem_mem hch0 hchlen
  have hlen' : (pySetItem heap pos (pyGetItem heap ch)).length = heap.length :=
    length_setItem hpos0 hposlen _
  refine ⟨by omega, ?_, hch0, hchlt, by omega, descends_of_par hdes hparch, rfl, ?_, ?_, ?_⟩
  · intro a ha
    rcases mem_setItem hpos0 hposlen ha with h1 | h1
    · exact hsub a h1
    · exact hsub _ (h1 ▸ hvmem)
  · intro i hi0 hin hich hpch
    have hpi0 : 0 ≤ par i := par_nonneg hi0
    have hpilt : par i < i := par_lt hi0
    rw [getItem_setItem hpos0 hposlen hpi0 (by omega) _,
        getItem_setItem hpos0 hposlen (by omega) (by omega) _]
    split_ifs with h1 h2 h2
    · exfalso; unfold par at h1 h2; omega
    · exact hmin i (by rw [← par_eq_iff hpos0 (by omega)]; exact h1) hich hin
    · rw [h2]; exact hF (by omega) ch hch0 hchlt hparch
    · exact hE i hi0 hin h2 h1
  · intro _ c hc0 hcn hpc
    have hcch : ch < c := by unfold par at hpc; omega
    have hc0' : 0 < c := by omega
    have hcpos : c ≠ pos := by omega
    have hpcpos : par c ≠ pos := by rw [hpc]; omega
    rw [hparch, getItem_setItem hpos0 hposlen hpos0 hposlen _,
        getItem_setItem hpos0 hposlen hc0 (by omega) _]
    rw [if_pos rfl, if_neg hcpos]
    have := hE c hc0' hcn hcpos hpcpos
    rwa [hpc] at this
  · intro hp0
    have hpp0 : 0 ≤ par p := par_nonneg hp0
    have hpplt : par p < p := par_lt hp0
    rw [getItem_setItem hpos0 hposlen hpp0 (by omega) _, if_neg (by omega)]
    exact hG hp0

/-- Leaving the loop: the guard failed, so `pos` has no child in range. -/
private theorem su_done {h : List PyAny} {p cp : Int} {heap : List PyAny} {pos : Int}
    (hinv : SUInv h p cp heap pos) (hg : ¬ cp < (h.length : Int)) :
    SUDone h p heap pos := by
  obtain ⟨hlen, hsub, hpos0, hposlt, hple, hdes, hcp, hE, hF, hG⟩ := hinv
  exact ⟨hlen, hsub, hpos0, hposlt, hple, hdes, by omega, hE, hG⟩

/-- Refilling the leaf and handing the result to `_siftdown`. -/
private theorem su_exit {h : List PyAny} {p : Int} {heap : List PyAny}
    {pos : Int} (hcmp : Comparable h) (hp0 : 0 ≤ p) (hd : SUDone h p heap pos) :
    IsHeapI (Converted._siftdown (pySetItem heap pos (pyGetItem h p)) p pos) := by
  obtain ⟨hlen, hsub, hpos0, hposlt, hple, hdes, hleaf, hE, hG⟩ := hd
  have hposlen : pos < (heap.length : Int) := by omega
  have hnew : pyGetItem h p ∈ h := getItem_mem hp0 (by omega)
  have hlen' : (pySetItem heap pos (pyGetItem h p)).length = heap.length :=
    length_setItem hpos0 hposlen _
  refine siftdown_isHeapI (h := pySetItem heap pos (pyGetItem h p)) (s := p) (p := pos) ?_ hp0 hpos0
    (by omega) hdes (by omega) ?_ ?_
  · refine comparable_sub hcmp ?_
    intro a ha
    rcases mem_setItem hpos0 hposlen ha with h1 | h1
    · exact hsub a h1
    · exact h1 ▸ hnew
  · intro i hi0 hin hich
    have hpi0 : 0 ≤ par i := par_nonneg hi0
    have hpilt : par i < i := par_lt hi0
    have hin' : i < (h.length : Int) := by omega
    have hpcpos : par i ≠ pos := by
      intro hc
      rcases (par_eq_iff hpos0 (by omega)).mp hc with h1 | h1 <;> omega
    rw [getItem_setItem hpos0 hposlen hpi0 (by omega) _,
        getItem_setItem hpos0 hposlen (by omega) (by omega) _,
        if_neg hpcpos, if_neg hich]
    exact hE i hi0 hin' hich hpcpos
  · intro hp0'
    have hpp0 : 0 ≤ par p := par_nonneg hp0'
    have hpplt : par p < p := par_lt hp0'
    rw [getItem_setItem hpos0 hposlen hpp0 (by omega) _,
        getItem_setItem hpos0 hposlen hpos0 hposlen _, if_neg (by omega), if_pos rfl]
    exact hG hp0'

/-! ## `_siftup` -/

private theorem siftup_order_spec (h : List PyAny) (p : Int) :
    ⦃⌜Comparable h ∧ 0 ≤ p ∧ p < (h.length : Int) ∧
       (∀ i : Int, 0 < i → i < (h.length : Int) → i ≠ p → par i ≠ p →
         pyGetItem h (par i) ≤ pyGetItem h i) ∧
       (0 < p → ∀ c : Int, 0 ≤ c → c < (h.length : Int) → par c = p →
         pyGetItem h (par p) ≤ pyGetItem h c) ∧
       (0 < p → pyGetItem h (par p) ≤ pyGetItem h p)⌝⦄
    siftupM h p ⦃⇓ r => ⌜IsHeapI r⌝⦄ := by
  simp only [siftupM, Converted._siftup, Id.run]
  mvcgen
  invariants
    · fun (b : MProd Int (MProd (List PyAny) Int)) =>
        (⟨((h.length : Int) - b.fst).toNat⟩ : ULift Nat)
    · ⇓ st => ⌜Sum.elim
        (fun (b : MProd Int (MProd (List PyAny) Int)) => SUInv h p b.fst b.snd.fst b.snd.snd)
        (fun (b : MProd Int (MProd (List PyAny) Int)) => SUDone h p b.snd.fst b.snd.snd) st⌝
  case vc1.step.isTrue.isTrue =>
    rename_i hpre b mb hg hc hinv
    obtain ⟨cp, heap, pos⟩ := b
    obtain ⟨hcmp, hp0, hp, hexc, hgfit, hfit⟩ := hpre
    simp only [Sum.elim, WhileVariant.eval, SVal.evalsTo_nil, pyLen_list, pyAdd_int,
      pyMul_int] at hg hc hinv ⊢
    obtain ⟨hmb, hI⟩ := hinv
    obtain ⟨hlen, hsub, hpos0, hposlt, -, -, hcpeq, -, -, -⟩ := id hI
    have hheapc : Comparable heap := comparable_sub hcmp hsub
    have hmb' : mb = ((h.length : Int) - cp).toNat := congrArg ULift.down hmb
    refine ⟨_, rfl, by omega, ?_⟩
    refine su_step hI (Or.inr rfl) hc.1 ?_
    intro sib hsib hne hsn
    have hsibcp : sib = cp := by rcases hsib with h1 | h1 <;> omega
    subst hsibcp
    exact not_lt_le (hheapc _ (getItem_mem (by omega) (by omega)) _
      (getItem_mem (by omega) (by omega))) hc.2
  case vc2.step.isTrue.isFalse =>
    rename_i hpre b mb hg hc hinv
    obtain ⟨cp, heap, pos⟩ := b
    obtain ⟨hcmp, hp0, hp, hexc, hgfit, hfit⟩ := hpre
    simp only [Sum.elim, WhileVariant.eval, SVal.evalsTo_nil, pyLen_list, pyAdd_int,
      pyMul_int] at hg hc hinv ⊢
    obtain ⟨hmb, hI⟩ := hinv
    obtain ⟨hlen, hsub, hpos0, hposlt, -, -, hcpeq, -, -, -⟩ := id hI
    have hmb' : mb = ((h.length : Int) - cp).toNat := congrArg ULift.down hmb
    refine ⟨_, rfl, by omega, ?_⟩
    refine su_step hI (Or.inl rfl) hg ?_
    intro sib hsib hne hsn
    have hsibcp : sib = cp + 1 := by rcases hsib with h1 | h1 <;> omega
    subst hsibcp
    exact lt_le (by by_contra hcon; exact hc ⟨hsn, hcon⟩)
  case vc3.step.isFalse =>
    rename_i hpre b mb hg hinv
    obtain ⟨cp, heap, pos⟩ := b
    simp only [Sum.elim, pyLen_list] at hg hinv ⊢
    exact su_done hinv.2 hg
  case vc4.pre =>
    rename_i hpre
    obtain ⟨hcmp, hp0, hp, hexc, hgfit, hfit⟩ := hpre
    simp only [Sum.elim, pyAdd_int, pyMul_int]
    exact su_init hp0 hp hexc hgfit hfit
  case vc5.post.success =>
    rename_i hpre r hinv
    obtain ⟨cp, heap, pos⟩ := r
    obtain ⟨hcmp, hp0, hp, hexc, hgfit, hfit⟩ := hpre
    simp only [Sum.elim] at hinv
    exact su_exit hcmp hp0 hinv

/-- `_siftup h p` heapifies, from the weakest precondition the loop needs: every edge holds but
the ones touching `p`, the hole's parent already fits below `p`'s children, and below `p` itself.
This is the form `heappop`/`heapreplace` can supply — there `p = 0` and the last two are vacuous,
while the edges out of the hole are exactly the ones a fresh root breaks. -/
theorem siftup_isHeapI' {h : List PyAny} {p : Int}
    (hcmp : Comparable h) (hp0 : 0 ≤ p) (hp : p < h.length)
    (hexc : ∀ i : Int, 0 < i → i < h.length → i ≠ p → par i ≠ p →
              pyGetItem h (par i) ≤ pyGetItem h i)
    (hgfit : 0 < p → ∀ c : Int, 0 ≤ c → c < h.length → par c = p →
              pyGetItem h (par p) ≤ pyGetItem h c)
    (hfit : 0 < p → pyGetItem h (par p) ≤ pyGetItem h p) :
    IsHeapI (Converted._siftup h p) :=
  siftup_order_spec h p ⟨hcmp, hp0, hp, hexc, hgfit, hfit⟩

/-- `_siftup h p` heapifies when `h` is ordered everywhere except at the hole `p`, and `p`'s own
parent fits below it. -/
theorem siftup_isHeapI {h : List PyAny} {p : Int}
    (hcmp : Comparable h) (hp0 : 0 ≤ p) (hp : p < h.length)
    (hexc : ∀ i : Int, 0 < i → i < h.length → i ≠ p →
              pyGetItem h (par i) ≤ pyGetItem h i)
    (hfit : 0 < p → pyGetItem h (par p) ≤ pyGetItem h p) :
    IsHeapI (Converted._siftup h p) := by
  refine siftup_isHeapI' hcmp hp0 hp (fun i hi0 hin hip _ => hexc i hi0 hin hip) ?_ hfit
  intro hppos c hc0 hcn hpc
  have hcc := (par_eq_iff (le_of_lt hppos) hc0).mp hpc
  have hcpos : 0 < c := by rcases hcc with h1 | h1 <;> omega
  have hcne : c ≠ p := by rcases hcc with h1 | h1 <;> omega
  have hstep := hexc c hcpos hcn hcne
  rw [hpc] at hstep
  exact ble_trans (hfit hppos) hstep

/-! ## `heapreplace` and `heappop` -/

theorem heapreplace_isHeap {h : List PyAny} {x : PyAny}
    (hcmp : Comparable (pySetItem h 0 x)) (hh : IsHeap h) (hne : 0 < h.length) :
    IsHeap (Converted.heapreplace h x).2 := by
  have hne' : (0 : Int) < (h.length : Int) := by exact_mod_cast hne
  have hlen : (pySetItem h 0 x).length = h.length := length_setItem (by norm_num) hne' x
  rw [← isHeapI_iff]
  show IsHeapI (Converted._siftup (pySetItem h 0 x) 0)
  refine siftup_isHeapI' hcmp (le_refl 0) (by omega) ?_
    (fun hc => absurd hc (by omega)) (fun hc => absurd hc (by omega))
  intro i hi0 hin hi hpi
  have hpi0 : 0 ≤ par i := par_nonneg hi0
  have hpilt : par i < i := par_lt hi0
  rw [getItem_setItem (by norm_num) hne' hpi0 (by omega) x,
      getItem_setItem (by norm_num) hne' (by omega) (by omega) x, if_neg hpi, if_neg hi]
  exact (isHeapI_iff h).mpr hh i hi0 (by omega)

theorem heappop_isHeap {h : List PyAny}
    (hcmp : Comparable h) (hh : IsHeap h) (hne : h ≠ []) :
    IsHeap (Converted.heappop h).2 := by
  have hlen : 0 < h.length := by cases h <;> simp_all
  simp only [Converted.heappop, Id.run]
  by_cases hT : pyTruthy (pyPopRest h) = true
  · rw [dif_pos hT]
    set d := pyPopRest h with hd
    have hdl : d = h.dropLast := popRest_eq h
    have hdlen : d.length = h.length - 1 := by rw [hdl]; simp
    have hdne : 0 < d.length := by
      cases hdd : d
      · exact absurd hdd ((pyTruthy_list _).mp hT)
      · simp [hdd]
    have hdne' : (0 : Int) < (d.length : Int) := by exact_mod_cast hdne
    have hsub : ∀ a ∈ d, a ∈ h := by rw [hdl]; exact fun a ha => List.dropLast_subset _ ha
    have hlast : pyPopValue h ∈ h := by
      rw [popValue_getItem hlen]; exact getItem_mem (by omega) (by omega)
    have hsetlen : (pySetItem d 0 (pyPopValue h)).length = d.length :=
      length_setItem (by norm_num) hdne' _
    have hcmp' : Comparable (pySetItem d 0 (pyPopValue h)) := by
      refine comparable_sub hcmp ?_
      intro a ha
      rcases mem_setItem (by norm_num) hdne' ha with h1 | h1
      · exact hsub a h1
      · exact h1 ▸ hlast
    show IsHeap (Converted._siftup (pySetItem d (0 : Int) (pyPopValue h)) 0)
    rw [← isHeapI_iff]
    refine siftup_isHeapI' hcmp' (le_refl 0) (by omega) ?_
      (fun hc => absurd hc (by omega)) (fun hc => absurd hc (by omega))
    intro i hi0 hin hi hpi
    have hpi0 : 0 ≤ par i := par_nonneg hi0
    have hpilt : par i < i := par_lt hi0
    rw [getItem_setItem (by norm_num) hdne' hpi0 (by omega) _,
        getItem_setItem (by norm_num) hdne' (by omega) (by omega) _, if_neg hpi, if_neg hi]
    have hin' : i < (d.length : Int) := by omega
    rw [hdl] at hin' ⊢
    rw [getItem_dropLast hpi0 (by omega), getItem_dropLast (by omega) hin']
    exact (isHeapI_iff h).mpr hh i hi0 (by omega)
  · rw [dif_neg hT]
    show IsHeap (pyPopRest h)
    have : pyPopRest h = [] := by
      by_contra hc
      exact hT ((pyTruthy_list _).mpr hc)
    rw [this]
    exact isHeap_nil

end Libraries.heapq

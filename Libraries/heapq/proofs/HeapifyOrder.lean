import Libraries.heapq.proofs.SiftupOrder
import Libraries.heapq.proofs.HeapPerm

/-!
# `heapify` builds a heap

`heapify` sifts every internal node once, bottom up, so mid-loop only the *bottom* of the tree is
ordered: the global invariant of `SiftupOrder` neither holds nor is restored at that point. What
does hold is `IsHeapFrom i` — every edge whose parent index is at least `i` — which the loop grows
downwards from `n // 2` to `0`, where it is the full invariant.

The two sift loops therefore get subtree-local re-proofs here (`siftdown_isHeapFrom`,
`siftup_isHeapFrom`), each with `IsHeapFrom`'s index bound threaded through the loop invariant.
-/

set_option linter.all false
set_option mvcgen.warning false
set_option maxHeartbeats 1000000

namespace Libraries.heapq

open PastaLean Std.Do

/-- Every edge whose parent index is at least `i` is in order: the subtrees rooted at `i`, `i+1`, …
Note the edge *into* `i` itself is not covered, since `par i < i`. -/
def IsHeapFrom (i : Int) (h : List PyAny) : Prop :=
  ∀ j : Int, 0 < j → j < h.length → i ≤ par j → pyGetItem h (par j) ≤ pyGetItem h j

theorem isHeapFrom_zero {h : List PyAny} : IsHeapFrom 0 h ↔ IsHeapI h := by
  constructor
  · intro H j hj0 hj; exact H j hj0 hj (par_nonneg hj0)
  · intro H j hj0 hj _; exact H j hj0 hj

/-- Above the top of the tree nothing is constrained. -/
theorem isHeapFrom_top {h : List PyAny} {i : Int} (hi : (h.length : Int) ≤ 2 * i + 1) :
    IsHeapFrom i h := by
  intro j hj0 hj hij
  exfalso; unfold par at hij; omega

/-! ## Small helpers (local copies of the ones the sibling files keep private) -/

private theorem mem_setItem {xs : List PyAny} {i : Int} (h0 : 0 ≤ i) (h1 : i < xs.length)
    {v b : PyAny} (hb : b ∈ pySetItem xs i v) : b ∈ xs ∨ b = v := by
  rw [setItem_eq_set h0 h1] at hb
  exact List.mem_or_eq_of_mem_set hb

private theorem descends_of_par {s pos c : Int} (hd : Descends s pos) (hc : par c = pos) :
    Descends s c := by
  obtain ⟨k, hk⟩ := hd
  exact ⟨k + 1, by rw [Function.iterate_succ_apply, hc]; exact hk⟩

/-- `par i < i` even at `i = 0`, where `par 0 = -1`. -/
private theorem par_lt' {i : Int} (hi : 0 ≤ i) : par i < i := by unfold par; omega

/-! ## `_siftdown`, localized

The hole starts at a leaf `p` and walks up to `s`; the edge `(par s, s)` is outside `IsHeapFrom s`,
which is why no "fits under its parent" hypothesis is needed here. -/

/-- The localized `_siftdown` loop invariant: every edge with parent index `≥ s` holds except the
ones touching the hole `pos`, plus what is needed to refill the hole. -/
private def DInv (h : List PyAny) (newitem : PyAny) (s : Int)
    (heap : List PyAny) (pos : Int) : Prop :=
  heap.length = h.length ∧
  (∀ x ∈ heap, x ∈ h) ∧
  0 ≤ pos ∧ pos < h.length ∧ Descends s pos ∧
  (∀ i : Int, 0 < i → i < h.length → i ≠ pos → s ≤ par i →
      pyGetItem heap (par i) ≤ pyGetItem heap i) ∧
  (∀ c : Int, 0 ≤ c → c < h.length → par c = pos → newitem ≤ pyGetItem heap c) ∧
  (s ≤ par pos → ∀ c : Int, 0 ≤ c → c < h.length → par c = pos →
      pyGetItem heap (par pos) ≤ pyGetItem heap c)

private theorem siftdownF_spec {h : List PyAny} {s p : Int}
    (hcmp : Comparable h)
    (hs : 0 ≤ s) (hp0 : 0 ≤ p) (hp : p < h.length)
    (hd : Descends s p)
    (hleaf : (h.length : Int) ≤ 2 * p + 1)
    (hexc : ∀ i : Int, 0 < i → i < h.length → i ≠ p → s ≤ par i →
              pyGetItem h (par i) ≤ pyGetItem h i) :
    ⦃⌜True⌝⦄ siftdownM h s p ⦃⇓ r => ⌜IsHeapFrom s r⌝⦄ := by
  simp only [siftdownM, Converted._siftdown, Id.run]
  mvcgen
  invariants
    · fun (b : MProd (List PyAny) Int) => (⟨b.snd.toNat⟩ : ULift Nat)
    · ⇓ st => ⌜Sum.elim
        (fun (b : MProd (List PyAny) Int) => DInv h (pyGetItem h p) s b.fst b.snd)
        (fun (b : MProd (List PyAny) Int) => DInv h (pyGetItem h p) s b.fst b.snd ∧
          (s ≤ par b.snd → pyGetItem b.fst (par b.snd) ≤ pyGetItem h p)) st⌝
  case vc4.pre =>
    simp only [Sum.elim]
    refine ⟨rfl, fun x hx => hx, hp0, hp, hd, hexc, ?_, ?_⟩
    · intro c hc0 hcn hcp
      rw [par_eq_iff hp0 hc0] at hcp
      exfalso; omega
    · intro _ c hc0 hcn hcp
      rw [par_eq_iff hp0 hc0] at hcp
      exfalso; omega
  case vc3.step.isFalse =>
    rename_i b mb hngt hinv
    obtain ⟨heap, pos⟩ := b
    simp only [Sum.elim] at hinv ⊢
    dsimp only at hngt hinv ⊢
    obtain ⟨hmb, hI⟩ := hinv
    refine ⟨hI, ?_⟩
    intro hple
    obtain ⟨hlen, hsub, hpos0, hposn, hdes, hord, hfit4, hfit5⟩ := hI
    have hle := Descends.le hs hdes
    exfalso; unfold par at hple; omega
  case vc2.step.isTrue.isFalse =>
    rename_i b mb hgt hnlt hinv
    obtain ⟨heap, pos⟩ := b
    simp only [Sum.elim] at hinv ⊢
    dsimp only at hgt hnlt hinv ⊢
    rw [shift_eq_par] at hnlt
    obtain ⟨hmb, hI⟩ := hinv
    refine ⟨hI, ?_⟩
    intro _
    obtain ⟨hlen, hsub, hpos0, hposn, hdes, hord, hfit4, hfit5⟩ := hI
    have hpos1 : 0 < pos := by omega
    have hpp0 : 0 ≤ par pos := par_nonneg hpos1
    have hpplt : par pos < pos := par_lt hpos1
    have hmem1 : pyGetItem h p ∈ h := getItem_mem hp0 hp
    have hmem2 : pyGetItem heap (par pos) ∈ h := hsub _ (getItem_mem hpp0 (by omega))
    exact not_lt_le (hcmp _ hmem1 _ hmem2) hnlt
  case vc5.post.success =>
    rename_i r hinv
    obtain ⟨heap, pos⟩ := r
    simp only [Sum.elim] at hinv
    dsimp only at hinv ⊢
    obtain ⟨⟨hlen, hsub, hpos0, hposn, hdes, hord, hfit4, hfit5⟩, hbreak⟩ := hinv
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
      have hpos1 : 0 < i := hi0
      have hpp0 : 0 ≤ par i := par_nonneg hi0
      rw [hrweq, hrwne (par i) hpp0 (by omega) (by omega)]
      exact hbreak hple
    · by_cases hci : par i = pos
      · rw [hci, hrweq, hrwne i (by omega) (by omega) hipos]
        exact hfit4 i (by omega) (by omega) hci
      · rw [hrwne (par i) (par_nonneg hi0) (by omega) hci, hrwne i (by omega) (by omega) hipos]
        exact hord i hi0 (by omega) hipos hple
  case vc1.step.isTrue.isTrue =>
    rename_i b mb hgt hlt hinv
    obtain ⟨heap, pos⟩ := b
    simp only [Sum.elim] at hinv ⊢
    dsimp only at hgt hlt hinv ⊢
    rw [shift_eq_par] at hlt ⊢
    obtain ⟨hmb, hI⟩ := hinv
    obtain ⟨hlen, hsub, hpos0, hposn, hdes, hord, hfit4, hfit5⟩ := hI
    have hpos1 : 0 < pos := by omega
    have hpp0 : 0 ≤ par pos := par_nonneg hpos1
    have hpplt : par pos < pos := par_lt hpos1
    -- `Descends` is what forbids stepping over `s`: past `s`, the parent is still `≥ s`.
    have hsp : s ≤ par pos := Descends.le hs (Descends.step hgt hdes)
    have hrwne : ∀ j : Int, 0 ≤ j → j < (h.length : Int) → j ≠ pos →
        pyGetItem (pySetItem heap pos (pyGetItem heap (par pos))) j = pyGetItem heap j :=
      fun j hj0 hj1 hjne => get_set_ne hpos0 (by omega) hj0 (by omega) _ hjne
    have hrweq : pyGetItem (pySetItem heap pos (pyGetItem heap (par pos))) pos
        = pyGetItem heap (par pos) := get_set_eq hpos0 (by omega) _
    have hmp : pyGetItem heap (par pos) ∈ h := hsub _ (getItem_mem hpp0 (by omega))
    refine ⟨(par pos).toNat, ?_, ?_, ?_⟩
    · rfl
    · have hmb' : mb = pos.toNat := congrArg ULift.down hmb
      omega
    · refine ⟨?_, ?_, hpp0, by omega, Descends.step (by omega) hdes, ?_, ?_, ?_⟩
      · rw [length_setItem hpos0 (by omega)]; exact hlen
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
        have hppp0 : 0 ≤ par (par pos) := par_nonneg hpp1
        have hppplt : par (par pos) < par pos := par_lt hpp1
        rw [hrwne (par (par pos)) hppp0 (by omega) (by omega)]
        have hbase : pyGetItem heap (par (par pos)) ≤ pyGetItem heap (par pos) :=
          hord (par pos) hpp1 (by omega) (by omega) hspp
        have hc1 : 0 < c := by rw [par_eq_iff hpp0 hc0] at hcp; omega
        by_cases hcpos : c = pos
        · rw [hcpos, hrweq]; exact hbase
        · rw [hrwne c hc0 hcn hcpos]
          have hch := hord c hc1 hcn hcpos (by rw [hcp]; omega)
          rw [hcp] at hch
          exact ble_trans hbase hch

/-- `_siftdown` restores the order of the subtrees rooted at `s` and above, given that it already
held everywhere but at the hole `p`. -/
theorem siftdown_isHeapFrom {h : List PyAny} {s p : Int}
    (hcmp : Comparable h)
    (hs : 0 ≤ s) (hp0 : 0 ≤ p) (hp : p < h.length)
    (hd : Descends s p)
    (hleaf : (h.length : Int) ≤ 2 * p + 1)
    (hexc : ∀ i : Int, 0 < i → i < h.length → i ≠ p → s ≤ par i →
              pyGetItem h (par i) ≤ pyGetItem h i) :
    IsHeapFrom s (Converted._siftdown h s p) :=
  siftdownF_spec hcmp hs hp0 hp hd hleaf hexc trivial

/-! ## `_siftup`, localized -/

/-- State of the localized `_siftup` loop: like `SiftupOrder`'s, but every edge obligation is
restricted to parents at index `≥ p`. -/
private def SUIv (h : List PyAny) (p cp : Int) (heap : List PyAny) (pos : Int) : Prop :=
  heap.length = h.length ∧
  (∀ a ∈ heap, a ∈ h) ∧
  0 ≤ pos ∧ pos < (h.length : Int) ∧ p ≤ pos ∧ Descends p pos ∧
  cp = 2 * pos + 1 ∧
  (∀ i : Int, 0 < i → i < (h.length : Int) → i ≠ pos → par i ≠ pos → p ≤ par i →
      pyGetItem heap (par i) ≤ pyGetItem heap i) ∧
  (p ≤ par pos → ∀ c : Int, 0 ≤ c → c < (h.length : Int) → par c = pos →
      pyGetItem heap (par pos) ≤ pyGetItem heap c)

/-- The same, once the hole has reached a leaf. -/
private def SUDn (h : List PyAny) (p : Int) (heap : List PyAny) (pos : Int) : Prop :=
  heap.length = h.length ∧
  (∀ a ∈ heap, a ∈ h) ∧
  0 ≤ pos ∧ pos < (h.length : Int) ∧ p ≤ pos ∧ Descends p pos ∧
  (h.length : Int) ≤ 2 * pos + 1 ∧
  (∀ i : Int, 0 < i → i < (h.length : Int) → i ≠ pos → par i ≠ pos → p ≤ par i →
      pyGetItem heap (par i) ≤ pyGetItem heap i)

private theorem su_init {h : List PyAny} {p : Int} (hp0 : 0 ≤ p) (hp : p < (h.length : Int))
    (hexc : ∀ i : Int, 0 < i → i < (h.length : Int) → i ≠ p → par i ≠ p → p ≤ par i →
      pyGetItem h (par i) ≤ pyGetItem h i) :
    SUIv h p (2 * p + 1) h p :=
  ⟨rfl, fun _ ha => ha, hp0, hp, le_refl _, Descends.refl _, rfl, hexc,
    fun hc => absurd hc (by have := par_lt' hp0; omega)⟩

/-- One turn of the loop: the hole moves from `pos` down to the smaller child `ch`. -/
private theorem su_step {h : List PyAny} {p cp : Int} {heap : List PyAny} {pos ch : Int}
    (hinv : SUIv h p cp heap pos) (hch : ch = cp ∨ ch = cp + 1)
    (hchlt : ch < (h.length : Int))
    (hmin : ∀ sib : Int, (sib = 2 * pos + 1 ∨ sib = 2 * pos + 2) → sib ≠ ch →
      sib < (h.length : Int) → pyGetItem heap ch ≤ pyGetItem heap sib) :
    SUIv h p (2 * ch + 1) (pySetItem heap pos (pyGetItem heap ch)) ch := by
  obtain ⟨hlen, hsub, hpos0, hposlt, hple, hdes, hcp, hE, hF⟩ := hinv
  have hposlen : pos < (heap.length : Int) := by omega
  have hch0 : 0 ≤ ch := by omega
  have hchlen : ch < (heap.length : Int) := by omega
  have hposch : pos < ch := by omega
  have hparch : par ch = pos := by unfold par; omega
  have hvmem : pyGetItem heap ch ∈ heap := getItem_mem hch0 hchlen
  refine ⟨by rw [length_setItem hpos0 hposlen]; exact hlen, ?_, hch0, hchlt, by omega,
    descends_of_par hdes hparch, rfl, ?_, ?_⟩
  · intro a ha
    rcases mem_setItem hpos0 hposlen ha with h1 | h1
    · exact hsub a h1
    · exact hsub _ (h1 ▸ hvmem)
  · intro i hi0 hin hich hpch hpi
    have hpi0 : 0 ≤ par i := par_nonneg hi0
    have hpilt : par i < i := par_lt hi0
    rw [getItem_setItem hpos0 hposlen hpi0 (by omega) _,
        getItem_setItem hpos0 hposlen (by omega) (by omega) _]
    split_ifs with h1 h2 h2
    · exfalso; unfold par at h1 h2; omega
    · exact hmin i (by rw [← par_eq_iff hpos0 (by omega)]; exact h1) hich hin
    · rw [h2]; exact hF (h2 ▸ hpi) ch hch0 hchlt hparch
    · exact hE i hi0 hin h2 h1 hpi
  · intro _ c hc0 hcn hpc
    have hcch : ch < c := by unfold par at hpc; omega
    have hc0' : 0 < c := by omega
    have hcpos : c ≠ pos := by omega
    have hpcpos : par c ≠ pos := by rw [hpc]; omega
    rw [hparch, getItem_setItem hpos0 hposlen hpos0 hposlen _,
        getItem_setItem hpos0 hposlen hc0 (by omega) _]
    rw [if_pos rfl, if_neg hcpos]
    have := hE c hc0' hcn hcpos hpcpos (by rw [hpc]; omega)
    rwa [hpc] at this

/-- Leaving the loop: the guard failed, so `pos` has no child in range. -/
private theorem su_done {h : List PyAny} {p cp : Int} {heap : List PyAny} {pos : Int}
    (hinv : SUIv h p cp heap pos) (hg : ¬ cp < (h.length : Int)) :
    SUDn h p heap pos := by
  obtain ⟨hlen, hsub, hpos0, hposlt, hple, hdes, hcp, hE, hF⟩ := hinv
  exact ⟨hlen, hsub, hpos0, hposlt, hple, hdes, by omega, hE⟩

/-- Refilling the leaf and handing the result to `_siftdown`. -/
private theorem su_exit {h : List PyAny} {p : Int} {heap : List PyAny}
    {pos : Int} (hcmp : Comparable h) (hp0 : 0 ≤ p) (hd : SUDn h p heap pos) :
    IsHeapFrom p (Converted._siftdown (pySetItem heap pos (pyGetItem h p)) p pos) := by
  obtain ⟨hlen, hsub, hpos0, hposlt, hple, hdes, hleaf, hE⟩ := hd
  have hposlen : pos < (heap.length : Int) := by omega
  have hnew : pyGetItem h p ∈ h := getItem_mem hp0 (by omega)
  have hlen' : (pySetItem heap pos (pyGetItem h p)).length = heap.length :=
    length_setItem hpos0 hposlen _
  refine siftdown_isHeapFrom (h := pySetItem heap pos (pyGetItem h p)) (s := p) (p := pos) ?_ hp0
    hpos0 (by omega) hdes (by omega) ?_
  · refine comparable_sub hcmp ?_
    intro a ha
    rcases mem_setItem hpos0 hposlen ha with h1 | h1
    · exact hsub a h1
    · exact h1 ▸ hnew
  · intro i hi0 hin hich hpi
    have hpi0 : 0 ≤ par i := par_nonneg hi0
    have hpilt : par i < i := par_lt hi0
    have hin' : i < (h.length : Int) := by omega
    have hpcpos : par i ≠ pos := by
      intro hc
      rcases (par_eq_iff hpos0 (by omega)).mp hc with h1 | h1 <;> omega
    rw [getItem_setItem hpos0 hposlen hpi0 (by omega) _,
        getItem_setItem hpos0 hposlen (by omega) (by omega) _,
        if_neg hpcpos, if_neg hich]
    exact hE i hi0 hin' hich hpcpos hpi

private theorem siftupF_spec (h : List PyAny) (p : Int) :
    ⦃⌜Comparable h ∧ 0 ≤ p ∧ p < (h.length : Int) ∧
       (∀ i : Int, 0 < i → i < (h.length : Int) → i ≠ p → par i ≠ p → p ≤ par i →
         pyGetItem h (par i) ≤ pyGetItem h i)⌝⦄
    siftupM h p ⦃⇓ r => ⌜IsHeapFrom p r⌝⦄ := by
  simp only [siftupM, Converted._siftup, Id.run]
  mvcgen
  invariants
    · fun (b : MProd Int (MProd (List PyAny) Int)) =>
        (⟨((h.length : Int) - b.fst).toNat⟩ : ULift Nat)
    · ⇓ st => ⌜Sum.elim
        (fun (b : MProd Int (MProd (List PyAny) Int)) => SUIv h p b.fst b.snd.fst b.snd.snd)
        (fun (b : MProd Int (MProd (List PyAny) Int)) => SUDn h p b.snd.fst b.snd.snd) st⌝
  case vc1.step.isTrue.isTrue =>
    rename_i hpre b mb hg hc hinv
    obtain ⟨cp, heap, pos⟩ := b
    obtain ⟨hcmp, hp0, hp, hexc⟩ := hpre
    simp only [Sum.elim, WhileVariant.eval, SVal.evalsTo_nil, pyLen_list, pyAdd_int,
      pyMul_int] at hg hc hinv ⊢
    obtain ⟨hmb, hI⟩ := hinv
    obtain ⟨hlen, hsub, hpos0, hposlt, -, -, hcpeq, -, -⟩ := id hI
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
    obtain ⟨hcmp, hp0, hp, hexc⟩ := hpre
    simp only [Sum.elim, WhileVariant.eval, SVal.evalsTo_nil, pyLen_list, pyAdd_int,
      pyMul_int] at hg hc hinv ⊢
    obtain ⟨hmb, hI⟩ := hinv
    obtain ⟨hlen, hsub, hpos0, hposlt, -, -, hcpeq, -, -⟩ := id hI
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
    obtain ⟨hcmp, hp0, hp, hexc⟩ := hpre
    simp only [Sum.elim, pyAdd_int, pyMul_int]
    exact su_init hp0 hp hexc
  case vc5.post.success =>
    rename_i hpre r hinv
    obtain ⟨cp, heap, pos⟩ := r
    obtain ⟨hcmp, hp0, hp, hexc⟩ := hpre
    simp only [Sum.elim] at hinv
    exact su_exit hcmp hp0 hinv

/-- `_siftup h p` orders the subtrees rooted at `p` and above, given that those rooted strictly
below it are already in order. This is the step `heapify` takes, and the global
`SiftupOrder.siftup_isHeapI` cannot supply it: mid-`heapify` the nodes below `p` are still raw. -/
theorem siftup_isHeapFrom {h : List PyAny} {p : Int} (hcmp : Comparable h)
    (hp0 : 0 ≤ p) (hp : p < h.length) (hrest : IsHeapFrom (p + 1) h) :
    IsHeapFrom p (Converted._siftup h p) :=
  siftupF_spec h p
    ⟨hcmp, hp0, hp, fun i hi0 hin _ hpne hple => hrest i hi0 hin (by omega)⟩

/-! ## `heapify` -/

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
  have hidx : ((pyRange k).reverse)[pref.length]? = some cur := by
    rw [hsplit]; simp
  rw [List.getElem?_reverse (by rw [hr]; omega), hr, pyRange_eq, List.getElem?_map,
    List.getElem?_range (by omega)] at hidx
  simp only [Option.map_some, Option.some.injEq] at hidx
  omega

theorem heapify_isHeapI_spec (h : List PyAny) (hcmp : Comparable h) :
    ⦃⌜True⌝⦄ heapifyM h ⦃⇓ r => ⌜IsHeapI r⌝⦄ := by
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
    have hcur0 : 0 ≤ cur := by omega
    have hcurlt : cur < (b.length : Int) := by omega
    have hbc : Comparable b := comparable_sub hcmp (fun a ha => hperm.mem_iff.mp ha)
    have hb1 : IsHeapFrom (cur + 1) b := fun j hj0 hj hij =>
      hinv j hj0 hj (by simp only [List.length_cons]; push_cast; omega)
    refine ⟨(siftup_perm b cur hcur0 hcurlt).trans hperm, ?_⟩
    rw [← hcur]
    exact siftup_isHeapFrom hbc hcur0 hcurlt hb1
  case vc2.pre =>
    refine ⟨List.Perm.refl _, ?_⟩
    refine isHeapFrom_top ?_
    rw [pyIter_reversed, hfd]
    have hr : ((pyRange ((h.length : Int) / 2)).reverse).length = ((h.length : Int) / 2).toNat := by
      simp [pyRange_eq]
    rw [hr]; omega
  all_goals simp_all [isHeapFrom_zero]

theorem heapify_isHeap {h : List PyAny} (hcmp : Comparable h) : IsHeap (Converted.heapify h) :=
  (isHeapI_iff _).mp (heapify_isHeapI_spec h hcmp trivial)

end Libraries.heapq

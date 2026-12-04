import Libraries.heapq.proofs.HeapInvariant

/-!
# `_siftdown` restores the heap invariant

`TheoremsHeapq` proves the sift loops keep the heap the right size; this file proves the one
that matters for `heappush`: starting from a list that is a heap except for a hole at `p`,
`_siftdown` returns a heap. The loop invariant is `Inv` below.
-/

set_option linter.all false
set_option mvcgen.warning false
set_option maxHeartbeats 1000000

namespace Libraries.heapq

open PastaLean Std.Do

/-- Appending past the end does not move the slots already there. -/
private theorem getItem_append_lt {xs : List PyAny} {x : PyAny} {j : Int}
    (hj0 : 0 ≤ j) (hj1 : j < xs.length) : pyGetItem (xs ++ [x]) j = pyGetItem xs j := by
  have hlt : j.toNat < xs.length := by omega
  rw [getItem_eq_getElem hj0 (by simp; omega), getItem_eq_getElem hj0 hj1,
    List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_left hlt]

/-- The `_siftdown` loop invariant: ordered except at the hole `pos`, with the sifted item and
the hole's parent both fitting under the hole. -/
private def Inv (h : List PyAny) (newitem : PyAny) (s : Int)
    (heap : List PyAny) (pos : Int) : Prop :=
  heap.length = h.length ∧
  (∀ x ∈ heap, x ∈ h) ∧
  0 ≤ pos ∧ pos < h.length ∧ Descends s pos ∧
  (∀ i : Int, 0 < i → i < h.length → i ≠ pos → pyGetItem heap (par i) ≤ pyGetItem heap i) ∧
  (∀ c : Int, 0 ≤ c → c < h.length → par c = pos → newitem ≤ pyGetItem heap c) ∧
  (0 < pos → ∀ c : Int, 0 ≤ c → c < h.length → par c = pos →
      pyGetItem heap (par pos) ≤ pyGetItem heap c) ∧
  (0 < s → pyGetItem heap (par s) ≤ newitem)

theorem siftdown_order_spec {h : List PyAny} {s p : Int}
    (hcmp : Comparable h)
    (hs : 0 ≤ s) (hp0 : 0 ≤ p) (hp : p < h.length)
    (hd : Descends s p)
    (hleaf : (h.length : Int) ≤ 2 * p + 1)
    (hexc : ∀ i : Int, 0 < i → i < h.length → i ≠ p →
              pyGetItem h (par i) ≤ pyGetItem h i)
    (hfit : 0 < s → pyGetItem h (par s) ≤ pyGetItem h p) :
    ⦃⌜True⌝⦄ siftdownM h s p ⦃⇓ r => ⌜IsHeapI r⌝⦄ := by
  simp only [siftdownM, Converted._siftdown, Id.run]
  mvcgen
  invariants
    · fun (b : MProd (List PyAny) Int) => (⟨b.snd.toNat⟩ : ULift Nat)
    · ⇓ st => ⌜Sum.elim
        (fun (b : MProd (List PyAny) Int) => Inv h (pyGetItem h p) s b.fst b.snd)
        (fun (b : MProd (List PyAny) Int) => Inv h (pyGetItem h p) s b.fst b.snd ∧
          (0 < b.snd → pyGetItem b.fst (par b.snd) ≤ pyGetItem h p)) st⌝
  case vc4.pre =>
    simp only [Sum.elim]
    refine ⟨rfl, fun x hx => hx, hp0, hp, hd, hexc, ?_, ?_, hfit⟩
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
    intro hpos1
    obtain ⟨hlen, hsub, hpos0, hposn, hdes, hord, hfit4, hfit5, hfit6⟩ := hI
    have hle := Descends.le hs hdes
    have hps : pos = s := by omega
    rw [hps]
    exact hfit6 (by omega)
  case vc2.step.isTrue.isFalse =>
    rename_i b mb hgt hnlt hinv
    obtain ⟨heap, pos⟩ := b
    simp only [Sum.elim] at hinv ⊢
    dsimp only at hgt hnlt hinv ⊢
    rw [shift_eq_par] at hnlt
    obtain ⟨hmb, hI⟩ := hinv
    refine ⟨hI, ?_⟩
    intro _
    obtain ⟨hlen, hsub, hpos0, hposn, hdes, hord, hfit4, hfit5, hfit6⟩ := hI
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
    obtain ⟨⟨hlen, hsub, hpos0, hposn, hdes, hord, hfit4, hfit5, hfit6⟩, hbreak⟩ := hinv
    have hrwne : ∀ j : Int, 0 ≤ j → j < (h.length : Int) → j ≠ pos →
        pyGetItem (pySetItem heap pos (pyGetItem h p)) j = pyGetItem heap j := fun j hj0 hj1 hjne =>
      get_set_ne hpos0 (by omega) hj0 (by omega) _ hjne
    have hrweq : pyGetItem (pySetItem heap pos (pyGetItem h p)) pos = pyGetItem h p :=
      get_set_eq hpos0 (by omega) _
    have hlen' : (pySetItem heap pos (pyGetItem h p)).length = heap.length :=
      length_setItem hpos0 (by omega) _
    intro i hi0 hin
    rw [hlen'] at hin
    by_cases hipos : i = pos
    · have hpl : par i < i := par_lt hi0
      have hpos1 : 0 < pos := by omega
      have hpp0 : 0 ≤ par pos := par_nonneg hpos1
      have hpplt : par pos < pos := par_lt hpos1
      rw [hipos, hrweq, hrwne (par pos) hpp0 (by omega) (by omega)]
      exact hbreak hpos1
    · by_cases hci : par i = pos
      · have hpl : par i < i := par_lt hi0
        rw [hci, hrweq, hrwne i (by omega) (by omega) hipos]
        exact hfit4 i (by omega) (by omega) hci
      · have hpl : par i < i := par_lt hi0
        rw [hrwne (par i) (par_nonneg hi0) (by omega) hci, hrwne i (by omega) (by omega) hipos]
        exact hord i hi0 (by omega) hipos
  case vc1.step.isTrue.isTrue =>
    rename_i b mb hgt hlt hinv
    obtain ⟨heap, pos⟩ := b
    simp only [Sum.elim] at hinv ⊢
    dsimp only at hgt hlt hinv ⊢
    rw [shift_eq_par] at hlt ⊢
    obtain ⟨hmb, hI⟩ := hinv
    obtain ⟨hlen, hsub, hpos0, hposn, hdes, hord, hfit4, hfit5, hfit6⟩ := hI
    have hpos1 : 0 < pos := by omega
    have hpp0 : 0 ≤ par pos := par_nonneg hpos1
    have hpplt : par pos < pos := par_lt hpos1
    have hrwne : ∀ j : Int, 0 ≤ j → j < (h.length : Int) → j ≠ pos →
        pyGetItem (pySetItem heap pos (pyGetItem heap (par pos))) j = pyGetItem heap j :=
      fun j hj0 hj1 hjne => get_set_ne hpos0 (by omega) hj0 (by omega) _ hjne
    have hrweq : pyGetItem (pySetItem heap pos (pyGetItem heap (par pos))) pos
        = pyGetItem heap (par pos) := get_set_eq hpos0 (by omega) _
    have hmp : pyGetItem heap (par pos) ∈ h := hsub _ (getItem_mem hpp0 (by omega))
    refine ⟨(par pos).toNat, ?_, ?_, ?_⟩
    · rfl
    · have hmb' : mb = pos.toNat := by simpa using hmb
      omega
    · refine ⟨?_, ?_, hpp0, by omega, Descends.step (by omega) hdes, ?_, ?_, ?_, ?_⟩
      · rw [length_setItem hpos0 (by omega)]; exact hlen
      · intro x hx
        rw [setItem_eq_set hpos0 (by omega)] at hx
        rcases List.mem_or_eq_of_mem_set hx with hx' | hx'
        · exact hsub _ hx'
        · exact hx' ▸ hmp
      · intro i hi0 hin hine
        have hpl : par i < i := par_lt hi0
        by_cases hipos : i = pos
        · rw [hipos, hrweq, hrwne (par pos) hpp0 (by omega) (by omega)]
          exact le_refl_of_cmp (hcmp _ hmp _ hmp)
        · by_cases hci : par i = pos
          · rw [hci, hrweq, hrwne i (by omega) hin hipos]
            exact hfit5 hpos1 i (by omega) hin hci
          · rw [hrwne (par i) (par_nonneg hi0) (by omega) hci, hrwne i (by omega) hin hipos]
            exact hord i hi0 hin hipos
      · intro c hc0 hcn hcp
        have hc1 : 0 < c := by rw [par_eq_iff hpp0 hc0] at hcp; omega
        by_cases hcpos : c = pos
        · rw [hcpos, hrweq]; exact lt_le hlt
        · rw [hrwne c hc0 hcn hcpos]
          have hch := hord c hc1 hcn hcpos
          rw [hcp] at hch
          exact ble_trans (lt_le hlt) hch
      · intro hpp1 c hc0 hcn hcp
        have hppp0 : 0 ≤ par (par pos) := par_nonneg hpp1
        have hppplt : par (par pos) < par pos := par_lt hpp1
        rw [hrwne (par (par pos)) hppp0 (by omega) (by omega)]
        have hbase : pyGetItem heap (par (par pos)) ≤ pyGetItem heap (par pos) :=
          hord (par pos) hpp1 (by omega) (by omega)
        have hc1 : 0 < c := by rw [par_eq_iff hpp0 hc0] at hcp; omega
        by_cases hcpos : c = pos
        · rw [hcpos, hrweq]; exact hbase
        · rw [hrwne c hc0 hcn hcpos]
          have hch := hord c hc1 hcn hcpos
          rw [hcp] at hch
          exact ble_trans hbase hch
      · intro hs1
        have hpsl : par s < s := par_lt hs1
        have hps0 : 0 ≤ par s := par_nonneg hs1
        rw [hrwne (par s) hps0 (by omega) (by omega)]
        exact hfit6 hs1

/-- `_siftdown` restores the heap invariant: with everything ordered except the hole at `p`,
sifting from `p` up to `s` leaves a heap. -/
theorem siftdown_isHeapI {h : List PyAny} {s p : Int}
    (hcmp : Comparable h)
    (hs : 0 ≤ s) (hp0 : 0 ≤ p) (hp : p < h.length)
    (hd : Descends s p)
    (hleaf : (h.length : Int) ≤ 2 * p + 1)
    (hexc : ∀ i : Int, 0 < i → i < h.length → i ≠ p →
              pyGetItem h (par i) ≤ pyGetItem h i)
    (hfit : 0 < s → pyGetItem h (par s) ≤ pyGetItem h p) :
    IsHeapI (Converted._siftdown h s p) :=
  siftdown_order_spec hcmp hs hp0 hp hd hleaf hexc hfit trivial

/-- `heappush` keeps the heap a heap. -/
theorem heappush_isHeap {h : List PyAny} {x : PyAny}
    (hcmp : Comparable (h ++ [x])) (hh : IsHeap h) :
    IsHeap (Converted.heappush h x) := by
  have hL : ((h ++ [x]).length : Int) = (h.length : Int) + 1 := by simp
  have key : IsHeapI (Converted._siftdown (h ++ [x]) 0 (((h ++ [x]).length : Int) - 1)) := by
    refine siftdown_isHeapI hcmp le_rfl (by omega) (by omega) (descends_zero (by omega))
      (by omega) ?_ (fun hc => absurd hc (lt_irrefl 0))
    intro i hi0 hin hine
    have hpl : par i < i := par_lt hi0
    have hi : i < (h.length : Int) := by omega
    rw [getItem_append_lt (by omega) hi, getItem_append_lt (par_nonneg hi0) (by omega)]
    exact (isHeapI_iff h).mpr hh i hi0 hi
  rw [isHeapI_iff] at key
  show IsHeap (Converted._siftdown (pyAppend h x) 0 (pyLen (pyAppend h x) -ₚ (1 : Int)))
  rw [pyAppend_eq, pySub_int, pyLen_list]
  exact key


end Libraries.heapq

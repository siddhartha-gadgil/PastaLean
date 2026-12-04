import Libraries.heapq.proofs.Basic

/-!
# Vocabulary for reasoning about `heapq`'s loops

`IsHeap` indexes with `Nat`; the converted code indexes with `Int`. `IsHeapI` is the same
property phrased the way the code reads, plus the index and `pySetItem` lemmas every loop proof
needs, and the comparability side condition `PyAny`'s partial order forces.
-/

set_option linter.all false
set_option maxHeartbeats 1000000

namespace Libraries.heapq

open PastaLean

/-- The parent index, exactly as `_siftdown` computes it (`(pos - 1) >> 1`). -/
def par (i : Int) : Int := (i - 1) / 2

theorem par_lt {i : Int} (h : 0 < i) : par i < i := by unfold par; omega
theorem par_nonneg {i : Int} (h : 0 < i) : 0 ≤ par i := by unfold par; omega

/-- `c` is a child of `pos` exactly when it is one of the two slots the sift loops compute. -/
theorem par_eq_iff {pos c : Int} (hp : 0 ≤ pos) (hc : 0 ≤ c) :
    par c = pos ↔ (c = 2 * pos + 1 ∨ c = 2 * pos + 2) := by
  unfold par; omega

/-- The heap invariant, indexed the way the converted code indexes. -/
def IsHeapI (h : List PyAny) : Prop :=
  ∀ i : Int, 0 < i → i < h.length → pyGetItem h (par i) ≤ pyGetItem h i

theorem isHeapI_iff (h : List PyAny) : IsHeapI h ↔ IsHeap h := by
  constructor
  · intro H i hi0 hi
    have hiI : (0 : Int) < (i : Int) := by exact_mod_cast hi0
    have hlI : (i : Int) < (h.length : Int) := by exact_mod_cast hi
    have := H (i : Int) hiI hlI
    rw [getItem_eq_getElem (par_nonneg hiI) (by have := par_lt hiI; omega),
        getItem_eq_getElem (by omega) hlI] at this
    have he : (par (i : Int)).toNat = (i - 1) / 2 := by unfold par; omega
    rw [he] at this
    simpa using this
  · intro H i hi0 hi
    have hn : (0 : Nat) < i.toNat := by omega
    have hl : i.toNat < h.length := by omega
    have := H i.toNat hn hl
    rw [getItem_eq_getElem (par_nonneg hi0) (by have := par_lt hi0; omega),
        getItem_eq_getElem (by omega) hi]
    have he : (par i).toNat = (i.toNat - 1) / 2 := by unfold par; omega
    rw [he]
    simpa using this

/-- `p` is `s` itself or a descendant of it: iterating `par` from `p` reaches `s`. The sift
loops walk `pos` up by `par`, so this is what keeps `pos` from stepping over `startpos`. -/
def Descends (s p : Int) : Prop := ∃ k : Nat, par^[k] p = s

theorem Descends.refl (s : Int) : Descends s s := ⟨0, rfl⟩

theorem Descends.le {s p : Int} (h0 : 0 ≤ s) (hd : Descends s p) : s ≤ p := by
  obtain ⟨k, hk⟩ := hd
  induction k generalizing p with
  | zero => simp at hk; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hle := ih hk
    have hnn : (0 : Int) ≤ par p := by omega
    unfold par at hnn hle
    omega

theorem Descends.step {s p : Int} (hlt : s < p) (hd : Descends s p) : Descends s (par p) := by
  obtain ⟨k, hk⟩ := hd
  cases k with
  | zero => simp at hk; omega
  | succ k => exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩

private theorem descends_zero_aux :
    ∀ (n : Nat) (p : Int), 0 ≤ p → p.toNat ≤ n → Descends 0 p := by
  intro n
  induction n with
  | zero => intro p hp hn; exact ⟨0, by show p = 0; omega⟩
  | succ n ih =>
    intro p hp hn
    rcases eq_or_lt_of_le hp with h | h
    · exact ⟨0, by show p = 0; omega⟩
    · have h1 : 0 ≤ par p := by unfold par; omega
      have h2 : (par p).toNat ≤ n := by unfold par; omega
      obtain ⟨k, hk⟩ := ih (par p) h1 h2
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

/-- From the root, everything is reachable: what `heappush` needs. -/
theorem descends_zero {p : Int} (hp : 0 ≤ p) : Descends 0 p :=
  descends_zero_aux p.toNat p hp (le_refl _)

/-- Reading a slot back out of a write. -/
theorem getItem_setItem {xs : List PyAny} {i j : Int} (hi0 : 0 ≤ i) (hi1 : i < xs.length)
    (hj0 : 0 ≤ j) (hj1 : j < xs.length) (v : PyAny) :
    pyGetItem (pySetItem xs i v) j = if j = i then v else pyGetItem xs j := by
  have hlen : (pySetItem xs i v).length = xs.length := length_setItem hi0 hi1 v
  rw [getItem_eq_getElem hj0 (by omega), getItem_eq_getElem hj0 hj1, setItem_eq_set hi0 hi1]
  by_cases hji : j = i
  · subst hji
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set, show j.toNat < xs.length by omega]
  · have h2 : i.toNat ≠ j.toNat := by omega
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set, h2, hji]

/-- Reading a slot other than the one written. -/
theorem get_set_ne {xs : List PyAny} {i j : Int} (hi0 : 0 ≤ i) (hi1 : i < xs.length)
    (hj0 : 0 ≤ j) (hj1 : j < xs.length) (v : PyAny) (hne : j ≠ i) :
    pyGetItem (pySetItem xs i v) j = pyGetItem xs j := by
  rw [getItem_setItem hi0 hi1 hj0 hj1, if_neg hne]

/-- Reading back the slot just written. -/
theorem get_set_eq {xs : List PyAny} {i : Int} (hi0 : 0 ≤ i) (hi1 : i < xs.length)
    (v : PyAny) : pyGetItem (pySetItem xs i v) i = v := by
  rw [getItem_setItem hi0 hi1 hi0 hi1, if_pos rfl]

/-- The parent index the sift loops actually compute, as `par`. -/
theorem shift_eq_par (i : Int) : pyShiftRight (i -ₚ (1 : Int)) (1 : Int) = par i := by
  rw [pySub_int, shiftRight_one]; rfl

/-- Every element compares with every element: `PyAny`'s order is total only here (Python raises
`TypeError` on `1 < "a"`, where `PyAny.cmp` is `none` and both `≤` directions are false). -/
def Comparable (xs : List PyAny) : Prop := ∀ a ∈ xs, ∀ b ∈ xs, Cmp a b

/-- Comparability only ever needs fewer elements. -/
theorem comparable_sub {xs ys : List PyAny} (hc : Comparable ys)
    (hs : ∀ a ∈ xs, a ∈ ys) : Comparable xs :=
  fun a ha b hb => hc a (hs a ha) b (hs b hb)

theorem Comparable.set {xs : List PyAny} (hc : Comparable xs) {i : Nat} {v : PyAny}
    (hv : v ∈ xs) : Comparable (xs.set i v) := by
  intro a ha b hb
  exact hc a (by rcases List.mem_or_eq_of_mem_set ha with h | h; exact h; exact h ▸ hv)
            b (by rcases List.mem_or_eq_of_mem_set hb with h | h; exact h; exact h ▸ hv)

theorem Comparable.setItem {xs : List PyAny} (hc : Comparable xs) {i : Int} {v : PyAny}
    (hi0 : 0 ≤ i) (hi1 : i < xs.length) (hv : v ∈ xs) : Comparable (pySetItem xs i v) := by
  rw [setItem_eq_set hi0 hi1]
  exact hc.set hv

/-- An in-range read lands on an element of the list. -/
theorem getItem_mem {xs : List PyAny} {i : Int} (hi0 : 0 ≤ i) (hi1 : i < xs.length) :
    pyGetItem xs i ∈ xs := by
  rw [getItem_eq_getElem hi0 hi1]
  have : i.toNat < xs.length := by omega
  simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem this] using
    List.getElem_mem this

end Libraries.heapq

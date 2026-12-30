import Libraries.heapq.proofs.Basic

/-!
# Vocabulary for reasoning about `heapq`'s loops

`IsHeap` indexes with `Nat`; the converted code indexes with `Int`. `IsHeap` is the same
property phrased the way the code reads, plus the index and `pySetItem` lemmas every loop proof
needs, and the comparability side condition `PyAny`'s partial order forces.
-/

set_option linter.all false
set_option maxHeartbeats 1000000

namespace Libraries.heapq

open PastaLean
open scoped PastaLean.Generic

variable {αₚ : Type} [Ord αₚ] [Inhabited αₚ] [Generic.PyOrd αₚ] [Generic.PyLe αₚ]
  [Generic.LawfulPyOrd αₚ]

/-- The parent index, exactly as `_siftdown` computes it (`(pos - 1) >> 1`). -/
def par (i : Int) : Int := (i - 1) / 2

theorem par_lt {i : Int} (h : 0 < i) : par i < i := by unfold par; omega
/-- The same at `i = 0`, where `par 0 = -1`. -/
theorem par_lt' {i : Int} (h : 0 ≤ i) : par i < i := by unfold par; omega
theorem par_nonneg {i : Int} (h : 0 < i) : 0 ≤ par i := by unfold par; omega

/-- `c` is a child of `pos` exactly when it is one of the two slots the sift loops compute. -/
theorem par_eq_iff {pos c : Int} (hp : 0 ≤ pos) (hc : 0 ≤ c) :
    par c = pos ↔ (c = 2 * pos + 1 ∨ c = 2 * pos + 2) := by
  unfold par; omega

/-- The heap invariant, indexed the way the converted code indexes. -/
def IsHeap (h : List αₚ) : Prop :=
  ∀ i : Int, 0 < i → i < h.length → pyGetItem h (par i) ≤ pyGetItem h i

theorem isHeap_nil : IsHeap ([] : List αₚ) := by intro i _ hi; simp at hi; omega

/-- The root is `≤` every other element: what makes popping the root a sort step. -/
theorem IsHeap.root_le {h : List αₚ} (hh : IsHeap h) :
    ∀ i : Int, 0 < i → i < h.length → pyGetItem h 0 ≤ pyGetItem h i := by
  have key : ∀ n : Nat, ∀ i : Int, i.toNat ≤ n → 0 < i → i < h.length →
      pyGetItem h 0 ≤ pyGetItem h i := by
    intro n
    induction n with
    | zero => intro i hn hi0 _; omega
    | succ n ih =>
      intro i hn hi0 hi
      have hplt : par i < i := par_lt hi0
      rcases eq_or_lt_of_le (par_nonneg hi0) with he | hp1
      · rw [he]; exact hh i hi0 hi
      · exact ble_trans (ih (par i) (by omega) hp1 (by omega)) (hh i hi0 hi)
  exact fun i => key i.toNat i (le_refl _)

/-- `heappop` returns a minimum of the heap. -/
theorem heappop_min {h : List αₚ} (hh : IsHeap h) (hne : h ≠ []) :
    ∀ i : Int, 0 < i → i < h.length → (Converted.heappop h).1 ≤ pyGetItem h i := by
  rw [heappop_fst h hne]; exact hh.root_le

/-- Every edge whose parent index is at least `i` is in order: the subtrees rooted at `i`, `i+1`, …
Note the edge *into* `i` itself is not covered, since `par i < i`. At `i = 0` it is `IsHeap`, and
above the top of the tree it is vacuous, which is what lets `heapify` grow it downwards. -/
def IsHeapFrom (i : Int) (h : List αₚ) : Prop :=
  ∀ j : Int, 0 < j → j < h.length → i ≤ par j → pyGetItem h (par j) ≤ pyGetItem h j

theorem isHeapFrom_zero {h : List αₚ} : IsHeapFrom 0 h ↔ IsHeap h :=
  ⟨fun H j hj0 hj => H j hj0 hj (par_nonneg hj0), fun H j hj0 hj _ => H j hj0 hj⟩

theorem isHeapFrom_top {h : List αₚ} {i : Int} (hi : (h.length : Int) ≤ 2 * i + 1) :
    IsHeapFrom i h := fun j hj0 hj hij => by exfalso; unfold par at hij; omega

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
theorem getItem_setItem {xs : List αₚ} {i j : Int} (hi0 : 0 ≤ i) (hi1 : i < xs.length)
    (hj0 : 0 ≤ j) (hj1 : j < xs.length) (v : αₚ) :
    pyGetItem (pySetItem xs i v) j = if j = i then v else pyGetItem xs j := by
  have hlen : (pySetItem xs i v).length = xs.length := length_setItem hi0 hi1 v
  rw [getItem_eq_getElem hj0 (by omega), getItem_eq_getElem hj0 hj1, setItem_eq_set hi0 hi1]
  by_cases hji : j = i
  · subst hji
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set, show j.toNat < xs.length by omega]
  · have h2 : i.toNat ≠ j.toNat := by omega
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set, h2, hji]

/-- Reading a slot other than the one written. -/
theorem get_set_ne {xs : List αₚ} {i j : Int} (hi0 : 0 ≤ i) (hi1 : i < xs.length)
    (hj0 : 0 ≤ j) (hj1 : j < xs.length) (v : αₚ) (hne : j ≠ i) :
    pyGetItem (pySetItem xs i v) j = pyGetItem xs j := by
  rw [getItem_setItem hi0 hi1 hj0 hj1, ite_eq_right hne]

/-- Reading back the slot just written. -/
theorem get_set_eq {xs : List αₚ} {i : Int} (hi0 : 0 ≤ i) (hi1 : i < xs.length)
    (v : αₚ) : pyGetItem (pySetItem xs i v) i = v := by
  rw [getItem_setItem hi0 hi1 hi0 hi1, ite_eq_left rfl]

/-- The parent index the sift loops actually compute, as `par`. -/
theorem shift_eq_par (i : Int) : pyShiftRight (i -ₚ (1 : Int)) (1 : Int) = par i := by
  rw [pySub_int, shiftRight_one]; rfl

/-- Every element compares with every element: the order is total only here (Python raises
`TypeError` on `1 < "a"`, where `PyAny.cmp` is `none` and both `≤` directions are false). -/
def Comparable (xs : List αₚ) : Prop := ∀ a ∈ xs, ∀ b ∈ xs, Cmp a b

/-- Comparability only ever needs fewer elements. -/
theorem comparable_sub {xs ys : List αₚ} (hc : Comparable ys)
    (hs : ∀ a ∈ xs, a ∈ ys) : Comparable xs :=
  fun a ha b hb => hc a (hs a ha) b (hs b hb)

/-- Dropping the last element keeps the heap a heap: no earlier slot moves. -/
theorem isHeap_dropLast {h : List αₚ} (hh : IsHeap h) : IsHeap h.dropLast := by
  intro i hi0 hin
  have hpilt : par i < i := par_lt hi0
  have hle : (h.dropLast.length : Int) ≤ (h.length : Int) := by
    exact_mod_cast (by simp : h.dropLast.length ≤ h.length)
  rw [getItem_dropLast (par_nonneg hi0) (by omega), getItem_dropLast (by omega) hin]
  exact hh i hi0 (by omega)

/-- Writing into a list adds at most the written value to its elements. -/
theorem mem_setItem {xs : List αₚ} {i : Int} (h0 : 0 ≤ i) (h1 : i < xs.length)
    {v b : αₚ} (hb : b ∈ pySetItem xs i v) : b ∈ xs ∨ b = v := by
  rw [setItem_eq_set h0 h1] at hb
  exact List.mem_or_eq_of_mem_set hb

/-- A child of a descendant is a descendant. -/
theorem descends_of_par {s pos c : Int} (hd : Descends s pos) (hc : par c = pos) :
    Descends s c := by
  obtain ⟨k, hk⟩ := hd
  exact ⟨k + 1, by rw [Function.iterate_succ_apply, hc]; exact hk⟩

/-- An in-range read lands on an element of the list. -/
theorem getItem_mem {xs : List αₚ} {i : Int} (hi0 : 0 ≤ i) (hi1 : i < xs.length) :
    pyGetItem xs i ∈ xs := by
  rw [getItem_eq_getElem hi0 hi1]
  have : i.toNat < xs.length := by omega
  simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem this] using
    List.getElem_mem this

end Libraries.heapq

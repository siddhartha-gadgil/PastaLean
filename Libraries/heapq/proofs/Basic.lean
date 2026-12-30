import PastaLean.PyAPI
import PastaLean.PyAPI.PyAnyProof
import Libraries.heapq.Converted
import Std.Tactic.Do

/-!
# Heap theorems for the converted `heapq`

About `Libraries.heapq.Converted` — PastaLean's translation of the heap algorithm of CPython's
`Lib/heapq.py`, https://github.com/python/cpython/blob/v3.12.3/Lib/heapq.py

The heap holds `PyAny`, the boxed Python value, so each theorem covers a heap of ints, floats,
strings or lists at once; the order lemmas split on the runtime type with `pyany_cases`.
-/

set_option linter.all false
set_option maxHeartbeats 1000000

namespace Libraries.heapq

open PastaLean Std.Do

/-! ## The order `heapq` compares with -/

theorem le_iff (a b : PyAny) : a ≤ b ↔ PyAny.ble a b = true := Iff.rfl
theorem lt_iff (a b : PyAny) : a < b ↔ PyAny.blt a b = true := Iff.rfl

theorem pyAny_ble_trans {a b c : PyAny} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rw [le_iff] at *
  pyany_cases a b c <;>
    simp_all [PyAny.ble, PyAny.cmp, PyAny.asNum, PyAny.toRat] <;>
    (try simp only [compare_lt_iff_lt] at *) <;>
    (try rcases hab with hab | hab) <;> (try rcases hbc with hbc | hbc) <;>
    subst_vars <;> (try push_cast at *) <;>
    first
      | exact Or.inl (Std.TransCmp.lt_trans hab hbc)
      | (left; linarith)
      | (right; linarith)
      | (left; assumption)
      | (right; assumption)
      | linarith
      | simp_all
      | skip

/-- Swapping the arguments swaps the verdict — on every runtime type at once. -/
theorem cmp_swap (a b : PyAny) : PyAny.cmp b a = (PyAny.cmp a b).map Ordering.swap := by
  pyany_cases a b <;>
    simp only [PyAny.cmp, PyAny.asNum, PyAny.toRat, Option.map_some, Option.map_none] <;>
    (try rfl) <;>
    congr 1 <;>
    exact Std.OrientedCmp.eq_swap ..

theorem pyAny_lt_le {a b : PyAny} (h : a < b) : a ≤ b := by
  rw [lt_iff] at h; rw [le_iff, PyAny.ble]; simp [PyAny.blt] at h; simp [h]

/-- Either direction holding means `cmp` answered, which is what rules the `TypeError` case out. -/
theorem pyAny_not_lt_le {a b : PyAny} (hc : a ≤ b ∨ b ≤ a) (h : ¬ a < b) : b ≤ a := by
  rcases hc with hc | hc
  · rw [lt_iff, PyAny.blt] at h
    rw [le_iff, PyAny.ble] at hc
    rw [le_iff, PyAny.ble, cmp_swap]
    cases hab : PyAny.cmp a b with
    | none => rw [hab] at hc; simp at hc
    | some o => cases o <;> simp_all
  · exact hc

open scoped PastaLean.Generic

/-- Python's order laws, for the boxed value. Totality is absent on purpose: `PyAny.cmp` is `none`
on mismatched tags, which is Python raising `TypeError` on `1 < "a"`, and there `a ≤ b` and `b ≤ a`
are both false. -/
instance : Generic.LawfulPyOrd PyAny where
  ble_trans := pyAny_ble_trans
  lt_le := pyAny_lt_le
  not_lt_le := pyAny_not_lt_le

section

variable {αₚ : Type} [Ord αₚ] [Inhabited αₚ] [Generic.PyOrd αₚ] [Generic.PyLe αₚ]
  [Generic.LawfulPyOrd αₚ]

abbrev Cmp (a b : αₚ) : Prop := Generic.Cmp a b

theorem ble_trans {a b c : αₚ} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  Generic.LawfulPyOrd.ble_trans hab hbc

theorem lt_le {a b : αₚ} (h : a < b) : a ≤ b := Generic.LawfulPyOrd.lt_le h

theorem not_lt_le {a b : αₚ} (hc : Cmp a b) (h : ¬ a < b) : b ≤ a :=
  Generic.LawfulPyOrd.not_lt_le hc h

theorem le_refl_of_cmp {a : αₚ} (hc : Cmp a a) : a ≤ a := hc.elim id id

end

variable {αₚ : Type} [Ord αₚ] [Inhabited αₚ] [Generic.PyOrd αₚ] [Generic.PyLe αₚ]
  [Generic.LawfulPyOrd αₚ]

/-! ## Reading the runtime's operations through to `List` -/

theorem pySub_int (a b : Int) : (a -ₚ b : Int) = a - b := rfl
theorem pyAdd_int (a b : Int) : (a +ₚ b : Int) = a + b := rfl
theorem pyMul_int (a b : Int) : (a *ₚ b : Int) = a * b := rfl
theorem pyLen_list (xs : List αₚ) : (pyLen xs : Int) = xs.length := rfl
theorem pyIter_reversed (xs : List Int) : pyIter (pyReversed xs) = xs.reverse := rfl

/-- `pos >> 1` lowers to `Int.fdiv`, which `omega` cannot see; on `≥ 0` it is `/`. -/
theorem shiftRight_one (a : Int) : (pyShiftRight a (1 : Int) : Int) = a / 2 := by
  show Int.fdiv a (2 ^ (1 : Int).toNat) = a / 2
  norm_num
  exact Int.fdiv_eq_ediv_of_nonneg a (by norm_num)

theorem setItem_eq_set {xs : List αₚ} {i : Int} (h0 : 0 ≤ i) (h1 : i < xs.length) (v : αₚ) :
    pySetItem xs i v = xs.set i.toNat v := by
  have hneg : ¬ (i < 0) := by omega
  simp [pySetItem, PySetItem.setItem, hneg]; omega

theorem length_setItem {xs : List αₚ} {i : Int} (h0 : 0 ≤ i) (h1 : i < xs.length) (v : αₚ) :
    (pySetItem xs i v).length = xs.length := by
  rw [setItem_eq_set h0 h1, List.length_set]

theorem getItem_eq_getElem {xs : List αₚ} {i : Int} (h0 : 0 ≤ i) (h1 : i < xs.length) :
    pyGetItem xs i = xs[i.toNat]! := by
  have hneg : ¬ (i < 0) := by omega
  have hlen : xs.length ≠ 0 := by omega
  simp [pyGetItem, PyGetItem.getItem, pyListGetItem, hneg, hlen]
  rw [ite_eq_right (by omega)]
  cases hx : xs[i.toNat]? with
  | none => simp [List.getElem?_eq_none_iff] at hx; omega
  | some v => simp [hx]

theorem pyAppend_eq (xs : List αₚ) (x : αₚ) : pyAppend xs x = xs ++ [x] := by
  simp [pyAppend, pyListAppend]

theorem pyTruthy_list (xs : List αₚ) : pyTruthy xs = true ↔ xs ≠ [] := by
  cases xs <;> simp [pyTruthy, PyTruthy.truthy]

theorem mem_pyRange {k i : Int} (hm : i ∈ pyRange k) : 0 ≤ i ∧ i < k := by
  simp [pyRange] at hm
  omega

/-- `list.pop()` leaves the list without its last element. -/
theorem popRest_eq (xs : List αₚ) : pyPopRest xs = xs.dropLast := by
  rcases xs with _ | ⟨x, t⟩
  · rfl
  · have hi : pyPopIndex (x :: t).length (-1) = (t.length : Int) := by
      simp [pyPopIndex]
    simp only [pyPopRest, PyPopRestSeq.popRestAt, hi]
    rw [ite_eq_left (by constructor <;> simp)]
    rw [List.dropLast_eq_eraseIdx (i := t.length) (by simp)]
    simp

/-- `list.pop()` returns the last element. -/
theorem popValue_eq (xs : List αₚ) (hne : xs ≠ []) :
    pyPopValue xs = xs.getLast hne := by
  rcases xs with _ | ⟨x, t⟩
  · exact absurd rfl hne
  · have hi : pyPopIndex (x :: t).length (-1) = (t.length : Int) := by
      simp [pyPopIndex]
    simp only [pyPopValue, PyPopValSeq.popValAt, hi]
    rw [ite_eq_left (by constructor <;> simp)]
    rw [List.getLast_eq_getElem, List.getElem!_eq_getElem?_getD]
    simp only [Int.toNat_natCast]
    rw [List.getElem?_eq_getElem (by simp)]
    simp

/-- The same, indexed the way the converted code indexes. -/
theorem popValue_getItem {xs : List αₚ} (hne : 0 < xs.length) :
    pyPopValue xs = pyGetItem xs ((xs.length : Int) - 1) := by
  have hi : pyPopIndex xs.length (-1) = (xs.length : Int) - 1 := by simp [pyPopIndex]; omega
  simp only [pyPopValue, PyPopValSeq.popValAt, hi]
  rw [ite_eq_left (by omega), getItem_eq_getElem (by omega) (by omega)]

/-- Dropping the last element does not move the slots before it. -/
theorem getItem_dropLast {xs : List αₚ} {i : Int} (h0 : 0 ≤ i)
    (h1 : i < (xs.dropLast.length : Int)) : pyGetItem xs.dropLast i = pyGetItem xs i := by
  have hdl : xs.dropLast.length = xs.length - 1 := by simp
  have hlt : i < (xs.length : Int) := by omega
  have hin : i.toNat < xs.dropLast.length := by omega
  rw [getItem_eq_getElem h0 h1, getItem_eq_getElem h0 hlt,
      List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hin, List.getElem?_eq_getElem (by omega)]
  simp

/-! ## The loops, retyped as the `Id` computations they are, so `mvcgen` sees them

The two sift loops are the only loops in `heapq`; everything else follows from what they do.
`HeapPerm` proves they permute — which settles the lengths too — and the order files that they
heapify. -/

def siftdownM (heap : List αₚ) (startpos pos : Int) : Id (List αₚ) :=
  Converted._siftdown heap startpos pos

def siftupM (heap : List αₚ) (pos : Int) : Id (List αₚ) := Converted._siftup heap pos

def heapifyM (x : List αₚ) : Id (List αₚ) := Converted.heapify x

/-! ## What the converted code returns -/

/-- `heappop` returns the element at index 0 — the root. -/
theorem heappop_fst (h : List αₚ) (hne : h ≠ []) :
    (Converted.heappop h).1 = pyGetItem h (0 : Int) := by
  match h with
  | [] => exact absurd rfl hne
  | [x] => rfl
  | x :: y :: xs =>
    simp only [Converted.heappop, popRest_eq, List.dropLast_cons₂]
    rw [dif_pos (show PastaLean.pyTruthy (x :: (y :: xs).dropLast) = true from rfl)]
    rfl

end Libraries.heapq

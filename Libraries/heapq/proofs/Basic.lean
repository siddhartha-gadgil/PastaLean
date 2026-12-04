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
set_option mvcgen.warning false
set_option maxHeartbeats 1000000

namespace Libraries.heapq

open PastaLean Std.Do

/-! ## The order `heapq` compares with -/

theorem le_iff (a b : PyAny) : a ≤ b ↔ PyAny.ble a b = true := Iff.rfl
theorem lt_iff (a b : PyAny) : a < b ↔ PyAny.blt a b = true := Iff.rfl

theorem ble_trans {a b c : PyAny} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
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

/-- `a` and `b` compare at all. Python raises `TypeError` on `1 < "a"`, and `PyAny.cmp` is `none`
there, which makes `a ≤ b` AND `b ≤ a` both false — so the order is total only on this. -/
def Cmp (a b : PyAny) : Prop := (PyAny.cmp a b).isSome

theorem lt_le {a b : PyAny} (h : a < b) : a ≤ b := by
  rw [lt_iff] at h; rw [le_iff, PyAny.ble]; simp [PyAny.blt] at h; simp [h]

theorem not_lt_le {a b : PyAny} (hc : Cmp a b) (h : ¬ a < b) : b ≤ a := by
  rw [lt_iff, PyAny.blt] at h
  rw [le_iff, PyAny.ble, cmp_swap]
  cases hab : PyAny.cmp a b with
  | none => rw [Cmp, hab] at hc; exact absurd hc (by simp)
  | some o => cases o <;> simp_all

theorem le_refl_of_cmp {a : PyAny} (hc : Cmp a a) : a ≤ a := by
  rw [le_iff, PyAny.ble]
  have hs := cmp_swap a a
  cases hab : PyAny.cmp a a with
  | none => rw [Cmp, hab] at hc; exact absurd hc (by simp)
  | some o => rw [hab] at hs; cases o <;> simp_all

/-! ## The heap invariant -/

/-- `heapq`'s invariant, counting from 0: every node is `≤` its two children. -/
def IsHeap (h : List PyAny) : Prop :=
  ∀ i : Nat, 0 < i → i < h.length → h[(i - 1) / 2]! ≤ h[i]!

theorem isHeap_nil : IsHeap [] := by intro i _ hi; simp at hi

theorem isHeap_singleton (x : PyAny) : IsHeap [x] := by intro i hi0 hi; simp at hi; omega

/-- The root is `≤` every other element: what makes popping the root a sort step. -/
theorem IsHeap.root_le {h : List PyAny} (hh : IsHeap h) :
    ∀ i : Nat, 0 < i → i < h.length → h[0]! ≤ h[i]! := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi0 hi
    have hp : (i - 1) / 2 < i := by omega
    rcases Nat.eq_zero_or_pos ((i - 1) / 2) with hz | hpos
    · have := hh i hi0 hi; rwa [hz] at this
    · exact ble_trans (ih _ hp hpos (by omega)) (hh i hi0 hi)

/-! ## Reading the runtime's operations through to `List` -/

theorem pySub_int (a b : Int) : (a -ₚ b : Int) = a - b := rfl
theorem pyAdd_int (a b : Int) : (a +ₚ b : Int) = a + b := rfl
theorem pyMul_int (a b : Int) : (a *ₚ b : Int) = a * b := rfl
theorem pyLen_list (xs : List PyAny) : (pyLen xs : Int) = xs.length := rfl
theorem pyIter_reversed (xs : List Int) : pyIter (pyReversed xs) = xs.reverse := rfl

/-- `pos >> 1` lowers to `Int.fdiv`, which `omega` cannot see; on `≥ 0` it is `/`. -/
theorem shiftRight_one (a : Int) : (pyShiftRight a (1 : Int) : Int) = a / 2 := by
  show Int.fdiv a (2 ^ (1 : Int).toNat) = a / 2
  norm_num
  exact Int.fdiv_eq_ediv_of_nonneg a (by norm_num)

theorem setItem_eq_set {xs : List PyAny} {i : Int} (h0 : 0 ≤ i) (h1 : i < xs.length) (v : PyAny) :
    pySetItem xs i v = xs.set i.toNat v := by
  have hneg : ¬ (i < 0) := by omega
  simp [pySetItem, PySetItem.setItem, hneg]; omega

theorem length_setItem {xs : List PyAny} {i : Int} (h0 : 0 ≤ i) (h1 : i < xs.length) (v : PyAny) :
    (pySetItem xs i v).length = xs.length := by
  rw [setItem_eq_set h0 h1, List.length_set]

theorem getItem_eq_getElem {xs : List PyAny} {i : Int} (h0 : 0 ≤ i) (h1 : i < xs.length) :
    pyGetItem xs i = xs[i.toNat]! := by
  have hneg : ¬ (i < 0) := by omega
  have hlen : xs.length ≠ 0 := by omega
  simp [pyGetItem, PyGetItem.getItem, pyListGetItem, hneg, hlen]
  rw [if_neg (by omega)]
  cases hx : xs[i.toNat]? <;> simp [hx]

theorem pyAppend_eq (xs : List PyAny) (x : PyAny) : pyAppend xs x = xs ++ [x] := by
  simp [pyAppend, pyListAppend]

theorem pyTruthy_list (xs : List PyAny) : pyTruthy xs = true ↔ xs ≠ [] := by
  cases xs <;> simp [pyTruthy, PyTruthy.truthy]

theorem mem_pyRange {k i : Int} (hm : i ∈ pyRange k) : 0 ≤ i ∧ i < k := by
  simp [pyRange] at hm
  omega

private theorem getItem_cons (x : PyAny) (xs : List PyAny) :
    pyGetItem (x :: xs) (0 : Int) = x := by
  simp [pyGetItem, PyGetItem.getItem, pyListGetItem]

/-- `list.pop()` leaves the list without its last element. -/
theorem popRest_eq (xs : List PyAny) : pyPopRest xs = xs.dropLast := by
  rcases xs with _ | ⟨x, t⟩
  · rfl
  · have hi : pyPopIndex (x :: t).length (-1) = (t.length : Int) := by
      simp [pyPopIndex]
    simp only [pyPopRest, PyPopRestSeq.popRestAt, hi]
    rw [if_pos (by constructor <;> simp)]
    rw [List.dropLast_eq_eraseIdx (i := t.length) (by simp)]
    simp

/-- `list.pop()` returns the last element. -/
theorem popValue_eq (xs : List PyAny) (hne : xs ≠ []) :
    pyPopValue xs = xs.getLast hne := by
  rcases xs with _ | ⟨x, t⟩
  · exact absurd rfl hne
  · have hi : pyPopIndex (x :: t).length (-1) = (t.length : Int) := by
      simp [pyPopIndex]
    simp only [pyPopValue, PyPopValSeq.popValAt, hi]
    rw [if_pos (by constructor <;> simp)]
    rw [List.getLast_eq_getElem, List.getElem!_eq_getElem?_getD]
    simp only [Int.toNat_natCast]
    rw [List.getElem?_eq_getElem (by simp)]
    simp

/-- The same, indexed the way the converted code indexes. -/
theorem popValue_getItem {xs : List PyAny} (hne : 0 < xs.length) :
    pyPopValue xs = pyGetItem xs ((xs.length : Int) - 1) := by
  have hi : pyPopIndex xs.length (-1) = (xs.length : Int) - 1 := by simp [pyPopIndex]; omega
  simp only [pyPopValue, PyPopValSeq.popValAt, hi]
  rw [if_pos (by omega), getItem_eq_getElem (by omega) (by omega)]

/-- Dropping the last element does not move the slots before it. -/
theorem getItem_dropLast {xs : List PyAny} {i : Int} (h0 : 0 ≤ i)
    (h1 : i < (xs.dropLast.length : Int)) : pyGetItem xs.dropLast i = pyGetItem xs i := by
  have hdl : xs.dropLast.length = xs.length - 1 := by simp
  have hlt : i < (xs.length : Int) := by omega
  have hin : i.toNat < xs.dropLast.length := by omega
  rw [getItem_eq_getElem h0 h1, getItem_eq_getElem h0 hlt,
      List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hin, List.getElem?_eq_getElem (by omega)]
  simp

/-! ## Every operation keeps the heap the size it should be

The two sift loops are the only loops in `heapq`; `mvcgen` discharges them from a measure plus
an invariant, and the rest of the module follows. -/

/-- The converted `_siftdown`, retyped as the `Id` computation it is, so `mvcgen` sees its loop. -/
def siftdownM (heap : List PyAny) (startpos pos : Int) : Id (List PyAny) :=
  Converted._siftdown heap startpos pos

theorem siftdown_spec (h : List PyAny) (s p : Int) :
    ⦃⌜0 ≤ s ∧ s ≤ p ∧ p < h.length⌝⦄ siftdownM h s p ⦃⇓ r => ⌜r.length = h.length⌝⦄ := by
  simp only [siftdownM, Converted._siftdown, Id.run]
  mvcgen
  invariants
    · fun (b : MProd (List PyAny) Int) => (⟨b.snd.toNat⟩ : ULift Nat)
    · ⇓ st => ⌜Sum.elim
        (fun (b : MProd (List PyAny) Int) =>
          b.fst.length = h.length ∧ 0 ≤ b.snd ∧ b.snd < h.length)
        (fun (b : MProd (List PyAny) Int) =>
          b.fst.length = h.length ∧ 0 ≤ b.snd ∧ b.snd < h.length) st⌝
  all_goals (simp_all [shiftRight_one, Sum.elim])
  · refine ⟨by omega, ?_, by omega, by omega⟩
    rw [length_setItem (by omega) (by omega)]; omega
  · omega
  · rw [length_setItem (by omega) (by omega)]; omega

theorem siftdown_length (h : List PyAny) (s p : Int)
    (h0 : 0 ≤ s) (h1 : s ≤ p) (h2 : p < h.length) :
    (Converted._siftdown h s p).length = h.length :=
  siftdown_spec h s p ⟨h0, h1, h2⟩

/-- The converted `_siftup`, retyped as the `Id` computation it is. -/
def siftupM (heap : List PyAny) (pos : Int) : Id (List PyAny) := Converted._siftup heap pos

theorem siftup_spec (h : List PyAny) (p : Int) :
    ⦃⌜0 ≤ p ∧ p < h.length⌝⦄ siftupM h p ⦃⇓ r => ⌜r.length = h.length⌝⦄ := by
  simp only [siftupM, Converted._siftup, Id.run]
  mvcgen
  invariants
    · fun (b : MProd Int (MProd (List PyAny) Int)) => (⟨(h.length - b.fst).toNat⟩ : ULift Nat)
    · ⇓ st => ⌜Sum.elim
        (fun (b : MProd Int (MProd (List PyAny) Int)) =>
          b.snd.fst.length = h.length ∧ 0 ≤ b.snd.snd ∧ b.snd.snd < h.length ∧
            p ≤ b.snd.snd ∧ b.fst = 2 * b.snd.snd + 1)
        (fun (b : MProd Int (MProd (List PyAny) Int)) =>
          b.snd.fst.length = h.length ∧ 0 ≤ b.snd.snd ∧ b.snd.snd < h.length ∧
            p ≤ b.snd.snd) st⌝
  case vc5.post.success =>
    rename_i r hinv
    obtain ⟨cp, hp, pos⟩ := r
    simp only [Sum.elim] at hinv
    obtain ⟨hl, h0, h1, hle⟩ := hinv
    dsimp only
    rw [siftdown_length _ p pos (by omega) hle
      (by rw [length_setItem (by omega) (by omega)]; omega)]
    rw [length_setItem (by omega) (by omega)]; omega
  all_goals (simp_all [pyLen_list, Sum.elim])
  · refine ⟨by omega, ?_, by omega, by omega⟩
    rw [length_setItem (by omega) (by omega)]; omega
  · refine ⟨?_, by omega, by omega⟩
    rw [length_setItem (by omega) (by omega)]; omega

theorem siftup_length (h : List PyAny) (p : Int) (h0 : 0 ≤ p) (h1 : p < h.length) :
    (Converted._siftup h p).length = h.length :=
  siftup_spec h p ⟨h0, h1⟩

theorem heappush_length (h : List PyAny) (x : PyAny) :
    (Converted.heappush h x).length = h.length + 1 := by
  show (Converted._siftdown (pyAppend h x) 0 (pyLen (pyAppend h x) -ₚ 1)).length = h.length + 1
  rw [siftdown_length _ _ _ (by norm_num) ?_ ?_] <;>
    simp [pyAppend_eq, pySub_int, pyLen_list] <;> omega

theorem heapreplace_length (h : List PyAny) (x : PyAny) (hne : 0 < h.length) :
    (Converted.heapreplace h x).2.length = h.length := by
  show (Converted._siftup (pySetItem h 0 x) 0).length = h.length
  rw [siftup_length _ _ (by norm_num)
    (by rw [length_setItem (by norm_num) (by exact_mod_cast hne)]; exact_mod_cast hne)]
  rw [length_setItem (by norm_num) (by exact_mod_cast hne)]

theorem heappop_length (h : List PyAny) (hne : h ≠ []) :
    (Converted.heappop h).2.length = h.length - 1 := by
  have hlen : 0 < h.length := by cases h <;> simp_all
  have hrest : (pyPopRest h).length = h.length - 1 := by rw [popRest_eq]; simp
  simp only [Converted.heappop, Id.run]
  by_cases hT : pyTruthy (pyPopRest h) = true
  · rw [dif_pos hT]
    have hne' : 0 < (pyPopRest h).length := by
      cases hpr : pyPopRest h
      · exact absurd hpr ((pyTruthy_list _).mp hT)
      · simp [hpr]
    show (Converted._siftup (pySetItem (pyPopRest h) 0 (pyPopValue h)) 0).length = h.length - 1
    rw [siftup_length _ _ (by norm_num)
      (by rw [length_setItem (by norm_num) (by exact_mod_cast hne')]; exact_mod_cast hne')]
    rw [length_setItem (by norm_num) (by exact_mod_cast hne')]
    exact hrest
  · rw [dif_neg hT]
    show (pyPopRest h).length = h.length - 1
    exact hrest

theorem heappushpop_length (h : List PyAny) (x : PyAny) :
    (Converted.heappushpop h x).2.length = h.length := by
  simp only [Converted.heappushpop, Id.run]
  by_cases hc : pyTruthy h = true ∧ pyGetItem h (0 : Int) < x
  · rw [dif_pos hc]
    have hne : 0 < h.length := by
      cases hh : h
      · exact absurd hh ((pyTruthy_list _).mp hc.1)
      · simp [hh]
    show (Converted._siftup (pySetItem h 0 x) 0).length = h.length
    rw [siftup_length _ _ (by norm_num)
      (by rw [length_setItem (by norm_num) (by exact_mod_cast hne)]; exact_mod_cast hne)]
    rw [length_setItem (by norm_num) (by exact_mod_cast hne)]
  · rw [dif_neg hc]
    rfl

/-- The converted `heapify`, retyped as the `Id` computation it is. -/
def heapifyM (x : List PyAny) : Id (List PyAny) := Converted.heapify x

theorem heapify_spec (h : List PyAny) :
    ⦃⌜True⌝⦄ heapifyM h ⦃⇓ r => ⌜r.length = h.length⌝⦄ := by
  simp only [heapifyM, Converted.heapify, Id.run]
  mvcgen
  invariants
    · ⇓ ⟨_, b⟩ => ⌜b.length = h.length⌝
  case vc1.step =>
    rename_i pref cur suff hsplit b hb
    have hmem : cur ∈ pyRange (pyFloorDiv (pyLen h) (2 : Int)) := by
      have : cur ∈ pyIter (pyReversed (pyRange (pyFloorDiv (pyLen h) (2 : Int)))) := by
        rw [hsplit]; simp
      simpa [pyIter_reversed] using this
    have hr := mem_pyRange hmem
    have hfd : pyFloorDiv (pyLen h) (2 : Int) = (h.length : Int) / 2 := by
      simp only [pyFloorDiv, PyFloorDiv.floorDiv, pyLen_list]
      norm_num
      exact Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)
    rw [hfd] at hr
    rw [siftup_length _ _ (by omega) (by omega)]
    exact hb
  all_goals simp_all

theorem heapify_length (h : List PyAny) : (Converted.heapify h).length = h.length :=
  heapify_spec h trivial

/-! ## What the converted code returns -/

/-- `heappop` returns the element at index 0 — the root. -/
theorem heappop_fst (h : List PyAny) (hne : h ≠ []) :
    (Converted.heappop h).1 = pyGetItem h (0 : Int) := by
  match h with
  | [] => exact absurd rfl hne
  | [x] => rfl
  | x :: y :: xs =>
    simp only [Converted.heappop, popRest_eq, List.dropLast_cons₂]
    rw [dif_pos (show PastaLean.pyTruthy (x :: (y :: xs).dropLast) = true from rfl)]
    rfl

/-- `heapreplace` returns the root. -/
theorem heapreplace_fst (h : List PyAny) (item : PyAny) :
    (Converted.heapreplace h item).1 = pyGetItem h (0 : Int) := rfl

/-- `heappop` returns a minimum of the heap. -/
theorem heappop_min {h : List PyAny} (hh : IsHeap h) (hne : h ≠ []) :
    ∀ i : Nat, 0 < i → i < h.length → (Converted.heappop h).1 ≤ h[i]! := by
  intro i hi0 hi
  rw [heappop_fst h hne]
  have : pyGetItem h (0 : Int) = h[0]! := by
    match h with
    | [] => exact absurd rfl hne
    | x :: t => simp [getItem_cons]
  rw [this]
  exact hh.root_le i hi0 hi

/-! ## Heapsort -/

/-- Pop until empty — the heapsort of `heapq`'s own module docstring. The `Nat` is fuel, since
Lean needs the recursion to be structural. -/
def drain : Nat → List PyAny → List PyAny
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs =>
      let r := Converted.heappop (x :: xs)
      r.1 :: drain n r.2

/-- With enough fuel, draining returns every element: heapsort loses nothing. -/
theorem drain_length (n : Nat) (h : List PyAny) (hn : h.length ≤ n) :
    (drain n h).length = h.length := by
  induction n generalizing h with
  | zero => cases h <;> simp_all [drain]
  | succ n ih =>
    cases h with
    | nil => simp [drain]
    | cons x xs =>
      have hpop : (Converted.heappop (x :: xs)).2.length = xs.length := by
        simpa using heappop_length (x :: xs) (by simp)
      simp only [List.length_cons] at hn
      simp only [drain, List.length_cons]
      rw [ih _ (by omega)]
      omega

end Libraries.heapq

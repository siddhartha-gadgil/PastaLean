import Libraries.heapq.proofs.Sorted

/-!
# The generated contracts, in the vocabulary of the proofs

`Libraries/heapq/ConvertedSpec.lean` states its contracts with the `Bool` predicates PastaLean
generated from `is_heap` and `comparable` in `cpython/heapq_core.contracts.py`. The proofs are
phrased in `Prop` (`IsHeap`, `Comparable`). These are the bridges between the two, and the proof
script each generated theorem is closed with.
-/

set_option linter.all false

namespace Libraries.heapq
open PastaLean
open scoped PastaLean.Generic List

variable {αₚ : Type} [Ord αₚ] [Inhabited αₚ] [DecidableEq αₚ] [Generic.PyOrd αₚ] [Generic.PyLe αₚ]
  [Generic.LawfulPyOrd αₚ]

theorem mem_pyRange_iff {k s i : Int} : i ∈ pyRange k s ↔ s ≤ i ∧ i < k := by
  simp [pyRange]
  constructor
  · rintro ⟨m, hm, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨(i - s).toNat, by omega, by omega⟩

theorem pyAll_map_iff {β : Type} {xs : List β} {f : β → Bool} :
    pyAll (xs.map f) = true ↔ ∀ x ∈ xs, f x = true := by
  simp [pyAll, PyAll.pyAll, pyIter, PyIterable.toPyList, pyBool, PyBool.pyBool]

theorem floorDiv_par {i : Int} (hi : 0 < i) : pyFloorDiv (i -ₚ (1 : Int)) (2 : Int) = par i := by
  rw [pySub_int]
  simp only [pyFloorDiv, PyFloorDiv.floorDiv, par, ite_eq_right (by decide : ¬ ((2 : Int) == 0) = true)]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]

theorem exists_index_of_mem {xs : List αₚ} {a : αₚ} (ha : a ∈ xs) :
    ∃ i : Int, 0 ≤ i ∧ i < xs.length ∧ pyGetItem xs i = a := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp ha
  have hn' : (n : Int) < (xs.length : Int) := by exact_mod_cast hn
  exact ⟨(n : Int), by omega, hn', by rw [getItem_eq_getElem (by omega) hn']; simp [List.getElem?_eq_getElem hn]⟩

/-- Every generated `all(… for i in range(…))` has one shape: a `Bool` test over an index range. -/
theorem pyAll_range_iff {k s : Int} {f : Int → Bool} :
    pyAll ((pyRange k s).map f) = true ↔ ∀ i : Int, s ≤ i → i < k → f i = true := by
  rw [pyAll_map_iff]
  exact ⟨fun H i h0 h1 => H i (mem_pyRange_iff.mpr ⟨h0, h1⟩),
         fun H i hi => H i (mem_pyRange_iff.mp hi).1 (mem_pyRange_iff.mp hi).2⟩

theorem is_heap_iff {h : List αₚ} : Converted.is_heap h = true ↔ IsHeap h := by
  simp only [Converted.is_heap, pyAll_range_iff, pyLen_list, IsHeap, decide_eq_true_eq]
  constructor
  · intro H i hi0 hi; rw [← floorDiv_par hi0]; exact H i (by omega) hi
  · intro H i hi0 hi; rw [floorDiv_par (by omega)]; exact H i (by omega) hi

theorem comparable_iff {h : List αₚ} : Converted.comparable h = true ↔ Comparable h := by
  simp only [Converted.comparable, pyAll_range_iff, pyLen_list, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · intro H a ha b hb
    obtain ⟨i, hi0, hi1, rfl⟩ := exists_index_of_mem ha
    obtain ⟨j, hj0, hj1, rfl⟩ := exists_index_of_mem hb
    exact H i hi0 hi1 j hj0 hj1
  · intro H i hi0 hi1 j hj0 hj1
    exact H _ (getItem_mem hi0 hi1) _ (getItem_mem hj0 hj1)

/-- `is_sorted`, in the `Prop` vocabulary of `Sorted.lean`. -/
theorem is_sorted_iff {xs : List αₚ} : Converted.is_sorted xs = true ↔ SortedI xs := by
  simp only [Converted.is_sorted, pyAll_range_iff, pySub_int, pyAdd_int, pyLen_list, SortedI,
    decide_eq_true_eq]
  exact forall_congr' fun i => ⟨fun H h0 h1 => H h0 (by omega), fun H h0 h1 => H h0 (by omega)⟩

theorem pyAddList_eq (xs ys : List αₚ) : xs +ₚ ys = xs ++ ys := rfl

/-- Overwriting a slot keeps comparability: the new list's elements all came from `xs ++ [v]`. -/
theorem comparable_setItem_zero {xs : List αₚ} {v : αₚ} (hc : Comparable (xs ++ [v]))
    (hne : 0 < xs.length) : Comparable (pySetItem xs 0 v) := by
  refine comparable_sub hc (fun a ha => ?_)
  rw [setItem_eq_set (le_refl 0) (by exact_mod_cast hne)] at ha
  rcases List.mem_or_eq_of_mem_set ha with h | h
  · exact List.mem_append_left _ h
  · exact h ▸ List.mem_append_right _ (by simp)

/-! ## Permutation -/

theorem perm_of_perm {a b : List αₚ} (h : a ~ b) : Converted.perm a b = true := by
  have hlen : (pyLen a == pyLen b) = true := by
    have : (pyLen a : Int) = pyLen b := by rw [pyLen_list, pyLen_list, h.length_eq]
    simp [this]
  unfold Converted.perm
  rw [ite_eq_left (by simp [pyTruthy, PyTruthy.truthy, hlen] : pyTruthy (pyLen a == pyLen b) = true)]
  show pyAll (List.map (fun x => pyCount a x == pyCount b x) (pyIter a)) = true
  rw [show pyIter a = a from rfl, pyAll_map_iff]
  intro x _
  show (pyCount a x == pyCount b x) = true
  simp [pyCount, PyCount.pyCount, pyListCount, PyListCount, h.count_eq]

/-! ## `heappop` returns a minimum

`heappop_min` indexes the ENTRY heap; the contract reads the EXIT one, so the bound is restated by
membership. The root compares with itself only because `Comparable` says so — `PyAny`'s `≤` is not
reflexive, since `cmp` is `none` on mismatched tags. -/

/-- What `heappop` leaves behind came out of the heap. -/
theorem heappop_snd_subset {h : List αₚ} (hne : h ≠ []) :
    ∀ y ∈ (Converted.heappop h).2, y ∈ h :=
  fun _ hy => (heappop_perm _ hne).mem_iff.mp (List.mem_cons_of_mem _ hy)

theorem heappop_min_mem {h : List αₚ} (hc : Comparable h) (hh : IsHeap h) (hne : h ≠ []) :
    ∀ y ∈ (Converted.heappop h).2, (Converted.heappop h).1 ≤ y := by
  intro y hy
  have hyh : y ∈ h := heappop_snd_subset hne y hy
  obtain ⟨i, hi0, hi1, rfl⟩ := exists_index_of_mem hyh
  rcases eq_or_lt_of_le hi0 with rfl | hipos
  · rw [heappop_fst h hne]; exact le_refl_of_cmp (hc _ hyh _ hyh)
  · exact heappop_min hh hne i hipos hi1

/-- A claim `all(... for i in range(len(xs)))` lowers to indices; this is it by element. -/
theorem forall_pyRange_getItem {xs : List αₚ} {P : αₚ → Prop} (h : ∀ a ∈ xs, P a) :
    ∀ i ∈ pyIter (pyRange (pyLen xs)), P (pyGetItem xs i) := by
  intro i hi
  simp only [pyIter, PyIterable.toPyList, id_eq] at hi
  obtain ⟨h0, h1⟩ := mem_pyRange_iff.mp hi
  rw [pyLen_list] at h1
  exact h _ (getItem_mem h0 h1)

theorem forall_index_iff {xs : List αₚ} {P : αₚ → Prop} :
    (∀ i ∈ pyIter (pyRange (pyLen xs)), P (pyGetItem xs i)) ↔ ∀ a ∈ xs, P a := by
  refine ⟨fun H a ha => ?_, forall_pyRange_getItem⟩
  obtain ⟨i, hi0, hi1, rfl⟩ := exists_index_of_mem ha
  exact H i (by simp only [pyIter, PyIterable.toPyList, id_eq]
                exact mem_pyRange_iff.mpr ⟨hi0, by rw [pyLen_list]; exact hi1⟩)

/-- Counting is decided, so this bridge runs both ways. -/
theorem perm_iff {a b : List αₚ} : Converted.perm a b = true ↔ a ~ b := by
  refine ⟨?_, perm_of_perm⟩
  intro H
  unfold Converted.perm at H
  by_cases hl : pyTruthy (pyLen a == pyLen b) = true
  · rw [ite_eq_left hl] at H
    have hlen : a.length = b.length := by
      simp only [pyTruthy, PyTruthy.truthy, beq_iff_eq, pyLen_list] at hl
      exact_mod_cast hl
    have hcount : ∀ x ∈ a, a.count x ≤ b.count x := by
      intro x hx
      have := (pyAll_map_iff.mp H) x (by simpa [pyIter, PyIterable.toPyList] using hx)
      simp only [pyCount, PyCount.pyCount, pyListCount, PyListCount, beq_iff_eq] at this
      omega
    exact (List.subperm_ext_iff.mpr hcount).perm_of_length_le (by omega)
  · rw [ite_eq_right hl] at H
    exact absurd (by simp [pyTruthy, PyTruthy.truthy, H]) hl

end Libraries.heapq

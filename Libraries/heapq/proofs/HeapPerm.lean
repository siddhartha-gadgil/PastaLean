import Libraries.heapq.proofs.HeapInvariant

/-!
# `heapq` only permutes

Every operation in the converted `heapq` returns a permutation of what it was given: nothing is
invented, lost or duplicated. The sift loops are the interesting part — mid-loop the list is *not*
a permutation of the input, because the loop overwrites the slot it is about to vacate. What is
preserved is the "hole" invariant: the list with slot `pos` refilled by `newitem` is.
-/

set_option linter.all false
set_option mvcgen.warning false
set_option maxHeartbeats 1000000

namespace Libraries.heapq

open PastaLean Std.Do
open scoped List

/-! ## Permutation toolkit for `List.set` -/

/-- Writing `v` over slot `i` and putting the evicted element back on the front is a permutation. -/
theorem perm_set_cons {α : Type _} (xs : List α) (i : Nat) (h : i < xs.length) (v : α) :
    xs[i] :: xs.set i v ~ v :: xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x t ih =>
    cases i with
    | zero => simpa using List.Perm.swap _ _ _
    | succ i =>
      have h' : i < t.length := by simpa using h
      simp only [List.set, List.getElem_cons_succ]
      exact (List.Perm.swap _ _ _).trans
        (((ih i h').cons x).trans (List.Perm.swap _ _ _))

/-- The step of both sift loops: moving `xs[j]` into slot `i` and `v` into slot `j` permutes
`xs` with `v` written at `i` — the two differ by a transposition. -/
theorem perm_set_set {α : Type _} (xs : List α) (i j : Nat) (hi : i < xs.length)
    (hj : j < xs.length) (hij : i ≠ j) (v : α) :
    (xs.set i xs[j]).set j v ~ xs.set i v := by
  have hlen : (xs.set i xs[j]).length = xs.length := by simp
  have hj' : j < (xs.set i xs[j]).length := by omega
  have hget : (xs.set i xs[j])[j] = xs[j] := by
    rw [List.getElem_set]; simp [Ne.symm hij]
  -- `xs[j] :: ((xs.set i xs[j]).set j v) ~ v :: xs.set i xs[j]`
  have h1 := perm_set_cons (xs.set i xs[j]) j hj' v
  rw [hget] at h1
  -- `xs[j] :: xs.set i v ~ v :: xs.set i xs[j]`
  have h2 : xs[j] :: xs.set i v ~ v :: xs.set i xs[j] := by
    refine List.Perm.cons_inv (a := xs[i]) ?_
    calc xs[i] :: xs[j] :: xs.set i v
        ~ xs[j] :: xs[i] :: xs.set i v := List.Perm.swap _ _ _
      _ ~ xs[j] :: v :: xs := (perm_set_cons xs i hi v).cons _
      _ ~ v :: xs[j] :: xs := List.Perm.swap _ _ _
      _ ~ v :: xs[i] :: xs.set i xs[j] := ((perm_set_cons xs i hi xs[j]).symm).cons _
      _ ~ xs[i] :: v :: xs.set i xs[j] := List.Perm.swap _ _ _
  exact List.Perm.cons_inv (h1.trans h2.symm)

/-! ## The same, phrased with the runtime's `Int`-indexed operations -/

theorem perm_setItem_cons {xs : List PyAny} {i : Int} (hi0 : 0 ≤ i) (hi1 : i < xs.length)
    (v : PyAny) : pyGetItem xs i :: pySetItem xs i v ~ v :: xs := by
  have hn : i.toNat < xs.length := by omega
  rw [setItem_eq_set hi0 hi1, getItem_eq_getElem hi0 hi1,
    List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  exact perm_set_cons xs i.toNat hn v

theorem perm_setItem_setItem {xs : List PyAny} {i j : Int} (hi0 : 0 ≤ i) (hi1 : i < xs.length)
    (hj0 : 0 ≤ j) (hj1 : j < xs.length) (hij : i ≠ j) (v : PyAny) :
    pySetItem (pySetItem xs i (pyGetItem xs j)) j v ~ pySetItem xs i v := by
  have hin : i.toNat < xs.length := by omega
  have hjn : j.toNat < xs.length := by omega
  have hlen : (pySetItem xs i (pyGetItem xs j)).length = xs.length :=
    length_setItem hi0 hi1 _
  rw [setItem_eq_set hj0 (by omega), setItem_eq_set hi0 hi1, setItem_eq_set hi0 hi1,
    getItem_eq_getElem hj0 hj1, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem hjn]
  exact perm_set_set xs i.toNat j.toNat hin hjn (by omega) v

/-! ## `_siftdown` -/

theorem siftdown_perm_spec (h : List PyAny) (s p : Int) :
    ⦃⌜0 ≤ s ∧ s ≤ p ∧ p < h.length⌝⦄ siftdownM h s p ⦃⇓ r => ⌜r ~ h⌝⦄ := by
  simp only [siftdownM, Converted._siftdown, Id.run]
  mvcgen
  invariants
    · fun (b : MProd (List PyAny) Int) => (⟨b.snd.toNat⟩ : ULift Nat)
    · ⇓ st => ⌜Sum.elim
        (fun (b : MProd (List PyAny) Int) =>
          b.fst.length = h.length ∧ 0 ≤ b.snd ∧ b.snd < h.length ∧
            pySetItem b.fst b.snd (pyGetItem h p) ~ h)
        (fun (b : MProd (List PyAny) Int) =>
          b.fst.length = h.length ∧ 0 ≤ b.snd ∧ b.snd < h.length ∧
            pySetItem b.fst b.snd (pyGetItem h p) ~ h) st⌝
  all_goals (simp_all [shiftRight_one, Sum.elim])
  · rename_i hpre b mb hs hlt hall
    obtain ⟨hs0, -, -⟩ := hpre
    obtain ⟨hm, hl, h0, h1, hperm⟩ := hall
    refine ⟨by omega, ?_, by omega, by omega, ?_⟩
    · rw [length_setItem (by omega) (by omega)]; omega
    · exact (perm_setItem_setItem (by omega) (by omega) (by omega) (by omega) (by omega) _).trans
        hperm
  · obtain ⟨-, -, hp⟩ := ‹0 ≤ s ∧ s ≤ p ∧ p < (h.length : Int)›
    refine ⟨by omega, ?_⟩
    rw [setItem_eq_set (by omega) (by omega), getItem_eq_getElem (by omega) (by omega),
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.set_getElem_self]

theorem siftdown_perm (h : List PyAny) (s p : Int)
    (h0 : 0 ≤ s) (h1 : s ≤ p) (h2 : p < h.length) :
    Converted._siftdown h s p ~ h :=
  siftdown_perm_spec h s p ⟨h0, h1, h2⟩

/-! ## `_siftup` -/

theorem siftup_perm_spec (h : List PyAny) (p : Int) :
    ⦃⌜0 ≤ p ∧ p < h.length⌝⦄ siftupM h p ⦃⇓ r => ⌜r ~ h⌝⦄ := by
  simp only [siftupM, Converted._siftup, Id.run]
  mvcgen
  invariants
    · fun (b : MProd Int (MProd (List PyAny) Int)) => (⟨(h.length - b.fst).toNat⟩ : ULift Nat)
    · ⇓ st => ⌜Sum.elim
        (fun (b : MProd Int (MProd (List PyAny) Int)) =>
          b.snd.fst.length = h.length ∧ 0 ≤ b.snd.snd ∧ b.snd.snd < h.length ∧
            p ≤ b.snd.snd ∧ b.fst = 2 * b.snd.snd + 1 ∧
            pySetItem b.snd.fst b.snd.snd (pyGetItem h p) ~ h)
        (fun (b : MProd Int (MProd (List PyAny) Int)) =>
          b.snd.fst.length = h.length ∧ 0 ≤ b.snd.snd ∧ b.snd.snd < h.length ∧
            p ≤ b.snd.snd ∧ pySetItem b.snd.fst b.snd.snd (pyGetItem h p) ~ h) st⌝
  case vc5.post.success =>
    rename_i hpre r hinv
    obtain ⟨hp0, -⟩ := hpre
    obtain ⟨cp, heapv, pos⟩ := r
    simp only [Sum.elim] at hinv
    obtain ⟨hl, h0, h1, hle, hperm⟩ := hinv
    dsimp only at *
    refine (siftdown_perm _ p pos (by omega) hle ?_).trans hperm
    rw [length_setItem (by omega) (by omega)]; omega
  all_goals (simp_all [pyLen_list, Sum.elim])
  · rename_i hpre b mb hg hc hall
    obtain ⟨hp0, -⟩ := hpre
    obtain ⟨hm, hl, h0, h1, hle, hcp, hperm⟩ := hall
    refine ⟨by omega, ?_, by omega, by omega, ?_⟩
    · rw [length_setItem (by omega) (by omega)]; omega
    · exact (perm_setItem_setItem (by omega) (by omega) (by omega) (by omega) (by omega) _).trans
        hperm
  · rename_i hpre b mb hg hc hall
    obtain ⟨hp0, -⟩ := hpre
    obtain ⟨hm, hl, h0, h1, hle, hcp, hperm⟩ := hall
    refine ⟨?_, by omega, by omega, ?_⟩
    · rw [length_setItem (by omega) (by omega)]; omega
    · exact (perm_setItem_setItem (by omega) (by omega) (by omega) (by omega) (by omega) _).trans
        hperm
  · obtain ⟨-, hp⟩ := ‹0 ≤ p ∧ p < (h.length : Int)›
    rw [setItem_eq_set (by omega) (by omega), getItem_eq_getElem (by omega) (by omega),
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.set_getElem_self]

theorem siftup_perm (h : List PyAny) (p : Int) (h0 : 0 ≤ p) (h1 : p < h.length) :
    Converted._siftup h p ~ h :=
  siftup_perm_spec h p ⟨h0, h1⟩

/-! ## `heappush` -/

theorem heappush_perm (h : List PyAny) (x : PyAny) : Converted.heappush h x ~ x :: h := by
  show Converted._siftdown (pyAppend h x) 0 (pyLen (pyAppend h x) -ₚ (1 : Int)) ~ x :: h
  have ha : pyAppend h x = h ++ [x] := pyAppend_eq h x
  have hidx : (pyLen (pyAppend h x) -ₚ (1 : Int)) = (h.length : Int) := by
    rw [pySub_int, ha, pyLen_list]; simp
  rw [hidx, ha]
  exact (siftdown_perm _ 0 _ le_rfl (by omega) (by simp)).trans List.perm_append_comm

/-! ## `heappop` -/

/-- `list.pop()` takes the element it returns out of the list, and nothing else. -/
theorem popValue_cons_popRest_perm (xs : List PyAny) (hne : xs ≠ []) :
    pyPopValue xs :: pyPopRest xs ~ xs := by
  rw [popValue_eq xs hne, popRest_eq]
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  show [xs.getLast hne] ++ xs.dropLast ~ xs.dropLast ++ [xs.getLast hne]
  exact List.perm_append_comm

theorem heappop_perm (h : List PyAny) (hne : h ≠ []) :
    (Converted.heappop h).1 :: (Converted.heappop h).2 ~ h := by
  have hbase := popValue_cons_popRest_perm h hne
  simp only [Converted.heappop, Id.run]
  by_cases hT : pyTruthy (pyPopRest h) = true
  · rw [dif_pos hT]
    have hne' : 0 < (pyPopRest h).length := by
      cases hpr : pyPopRest h
      · exact absurd hpr ((pyTruthy_list _).mp hT)
      · simp [hpr]
    show pyGetItem (pyPopRest h) (0 : Int) ::
      Converted._siftup (pySetItem (pyPopRest h) 0 (pyPopValue h)) 0 ~ h
    have hs := siftup_perm (pySetItem (pyPopRest h) 0 (pyPopValue h)) 0 (by norm_num)
      (by rw [length_setItem (by norm_num) (by exact_mod_cast hne')]; exact_mod_cast hne')
    exact (hs.cons _).trans
      ((perm_setItem_cons (by norm_num) (by exact_mod_cast hne') _).trans hbase)
  · rw [dif_neg hT]
    exact hbase

/-! ## `heapreplace` and `heappushpop` -/

private theorem replace_perm (h : List PyAny) (x : PyAny) (hne : 0 < h.length) :
    pyGetItem h (0 : Int) :: Converted._siftup (pySetItem h 0 x) 0 ~ x :: h := by
  have hs := siftup_perm (pySetItem h 0 x) 0 (by norm_num)
    (by rw [length_setItem (by norm_num) (by exact_mod_cast hne)]; exact_mod_cast hne)
  exact (hs.cons _).trans (perm_setItem_cons (by norm_num) (by exact_mod_cast hne) x)

theorem heapreplace_perm (h : List PyAny) (x : PyAny) (hne : 0 < h.length) :
    (Converted.heapreplace h x).1 :: (Converted.heapreplace h x).2 ~ x :: h :=
  replace_perm h x hne

theorem heappushpop_perm (h : List PyAny) (x : PyAny) :
    (Converted.heappushpop h x).1 :: (Converted.heappushpop h x).2 ~ x :: h := by
  simp only [Converted.heappushpop, Id.run]
  by_cases hc : pyTruthy h = true ∧ pyGetItem h (0 : Int) < x
  · rw [dif_pos hc]
    have hne : 0 < h.length := by
      cases hh : h
      · exact absurd hh ((pyTruthy_list _).mp hc.1)
      · simp [hh]
    exact replace_perm h x hne
  · rw [dif_neg hc]
    exact List.Perm.refl _

/-! ## `heapify` -/

theorem heapify_perm_spec (h : List PyAny) : ⦃⌜True⌝⦄ heapifyM h ⦃⇓ r => ⌜r ~ h⌝⦄ := by
  simp only [heapifyM, Converted.heapify, Id.run]
  mvcgen
  invariants
    · ⇓ ⟨_, b⟩ => ⌜b ~ h⌝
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
    have hblen : b.length = h.length := hb.length_eq
    exact (siftup_perm b cur (by omega) (by omega)).trans hb
  all_goals simp_all

theorem heapify_perm (h : List PyAny) : Converted.heapify h ~ h := heapify_perm_spec h trivial

/-! ## Heapsort -/

/-- Draining the heap returns exactly the elements it was given: heapsort permutes. -/
theorem drain_perm (n : Nat) (h : List PyAny) (hn : h.length ≤ n) : drain n h ~ h := by
  induction n generalizing h with
  | zero =>
    cases h with
    | nil => exact List.Perm.refl _
    | cons x xs => simp at hn
  | succ n ih =>
    cases h with
    | nil => exact List.Perm.refl _
    | cons x xs =>
      have hpop := heappop_perm (x :: xs) (by simp)
      have hlen : (Converted.heappop (x :: xs)).2.length = xs.length := by
        simpa using heappop_length (x :: xs) (by simp)
      simp only [List.length_cons] at hn
      show (Converted.heappop (x :: xs)).1 :: drain n (Converted.heappop (x :: xs)).2 ~ x :: xs
      exact ((ih _ (by omega)).cons _).trans hpop

end Libraries.heapq

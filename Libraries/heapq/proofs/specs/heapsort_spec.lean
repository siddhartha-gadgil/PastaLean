mvcgen [heapsort, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start] invariants
· ⇓⟨cur, h, out⟩ =>
  ⌜let i := (cur.prefix.length : Int);
    ((((PastaLean.pyTruthy (is_heap h) = true ∧ PastaLean.pyTruthy (comparable h) = true) ∧
            PastaLean.pyTruthy (is_sorted out) = true) ∧
          PastaLean.pyTruthy (perm (out +ₚ h) x) = true) ∧
        PastaLean.pyLen out = i) ∧
      ∀ a ∈ PastaLean.pyIter (PastaLean.pyRange (PastaLean.pyLen out)),
        ∀ b ∈ PastaLean.pyIter (PastaLean.pyRange (PastaLean.pyLen h)), out⦋a⦌ ≤ h⦋b⦌⌝
case vc2.pre =>
  rename_i hx hH hO hC
  have hC' : Comparable x := comparable_iff.mp hC
  have hp : List.Perm ((Converted.heapify x).run) x := heapify_perm x
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · show Converted.is_heap ((Converted.heapify x).run) = true
    exact is_heap_iff.mpr (heapify_isHeap hC')
  · show Converted.comparable ((Converted.heapify x).run) = true
    exact comparable_iff.mpr (comparable_sub hC' (fun y hy => hp.mem_iff.mp hy))
  · show Converted.is_sorted ([] : List αₚ) = true
    exact is_sorted_iff.mpr sortedI_nil
  · show Converted.perm ([] ++ (Converted.heapify x).run) x = true
    exact perm_of_perm (by simpa using hp)
  · rfl
  · have hnil : hO = ([] : List αₚ) := rfl
    rw [hnil]
    intro a ha
    simp [pyIter, PyIterable.toPyList, pyRange, pyLen_list] at ha
case vc1.step =>
  rename_i hx0 hH0 hO0 hC0 pref cur suff hsplit b hb1 hb2 hpv hh1 hv hout hinv
  obtain ⟨⟨⟨⟨hA, hB⟩, hSo⟩, hPe⟩, hLe⟩ := hinv.1
  have hCross := hinv.2
  have hHeap : IsHeap b.1 := is_heap_iff.mp hA
  have hCmp : Comparable b.1 := comparable_iff.mp hB
  have hSort : SortedI b.2 := is_sorted_iff.mp hSo
  have hPerm : List.Perm (b.2 ++ b.1) x := perm_iff.mp hPe
  have hlen2 : b.2.length = pref.length := by simp [pyLen_list] at hLe; omega
  have hxlen : pref.length < x.length := by
    have := congrArg List.length hsplit
    simp [pyLen_list] at this
    omega
  have hne : b.1 ≠ [] := by
    have := hPerm.length_eq
    simp at this
    intro hcon
    rw [hcon] at this
    simp at this
    omega
  have hCrossE : ∀ a ∈ b.2, ∀ i ∈ pyIter (pyRange (pyLen b.1)), a ≤ b.1⦋i⦌ :=
    (forall_index_iff (P := fun y => ∀ i ∈ pyIter (pyRange (pyLen b.1)), y ≤ b.1⦋i⦌)).mp hCross
  have hCross' : ∀ a ∈ b.2, ∀ c ∈ b.1, a ≤ c := fun a ha c hc =>
    forall_index_iff.mp (hCrossE a ha) c hc
  have hpop : List.Perm ((Converted.heappop b.1).1 :: (Converted.heappop b.1).2) b.1 :=
    heappop_perm b.1 hne
  have hvmem : (Converted.heappop b.1).1 ∈ b.1 := hpop.mem_iff.mp (by simp)
  rw [show hout = b.2 ++ [(Converted.heappop b.1).1] from pyAppend_eq _ _,
      show hh1 = (Converted.heappop b.1).2 from rfl]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact is_heap_iff.mpr (heappop_isHeap hCmp hHeap hne)
  · exact comparable_iff.mpr (comparable_sub hCmp (heappop_snd_subset hne))
  · exact is_sorted_iff.mpr (sortedI_append hSort (fun a ha => hCross' a ha _ hvmem))
  · refine perm_of_perm ?_
    rw [show (b.2 ++ [(Converted.heappop b.1).1]) +ₚ (Converted.heappop b.1).2
          = b.2 ++ ((Converted.heappop b.1).1 :: (Converted.heappop b.1).2) by
          rw [pyAddList_eq]; simp]
    exact (hpop.append_left b.2).trans hPerm
  · show ((b.2 ++ [(Converted.heappop b.1).1]).length : Int) = ((pref ++ [cur]).length : Int)
    simp [hlen2]
  · refine (forall_index_iff (P := fun y =>
      ∀ i ∈ pyIter (pyRange (pyLen (Converted.heappop b.1).2)),
        y ≤ (Converted.heappop b.1).2⦋i⦌)).mpr (fun a ha =>
          forall_index_iff.mpr (fun c hc => ?_))
    rcases List.mem_append.mp ha with h | h
    · exact hCross' a h c (heappop_snd_subset hne c hc)
    · rw [List.mem_singleton.mp h]
      exact heappop_min_mem hCmp hHeap hne c hc
case vc3.post.success =>
  rename_i hx0 hH0 hO0 hC0 r hr hinv
  obtain ⟨⟨⟨⟨-, -⟩, hs⟩, hd⟩, he⟩ := hinv.1
  have hP : List.Perm (r.2 ++ r.1) x := perm_iff.mp hd
  have hlen : r.2.length = x.length := by
    simp [pyLen_list] at he
    omega
  have hnil : r.1 = [] := by
    have := hP.length_eq
    simp at this
    exact List.length_eq_zero_iff.mp (by omega)
  exact ⟨hs, perm_of_perm (by simpa [hnil] using hP)⟩

intro hpre
simp only [pyTruthy, PyTruthy.truthy, pyAddList_eq, pyLen_list] at hpre
obtain ⟨⟨hc, hh⟩, hne⟩ := hpre
have hne' : 0 < heap.length := by exact_mod_cast hne
refine ⟨⟨?_, ?_⟩, ?_⟩
· exact is_heap_iff.mpr (heapreplace_isHeap (comparable_setItem_zero (comparable_iff.mp hc) hne')
    (is_heap_iff.mp hh) hne')
· show Converted.perm ((Converted.heapreplace heap item).1 :: (Converted.heapreplace heap item).2)
    (heap ++ [item]) = true
  exact perm_of_perm ((heapreplace_perm heap item hne').trans
    (List.perm_append_comm (l₁ := [item]) (l₂ := heap)))
· show ((Converted.heapreplace heap item).2.length : Int) = (heap.length : Int)
  rw [heapreplace_length heap item hne']

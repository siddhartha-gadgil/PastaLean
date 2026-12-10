intro hpre
simp only [pyTruthy, PyTruthy.truthy, pyLen_list] at hpre
obtain ⟨⟨hc, hh⟩, hne⟩ := hpre
have hlen : 0 < heap.length := by exact_mod_cast hne
have hne' : heap ≠ [] := by cases heap <;> simp_all
have hC : Comparable heap := comparable_iff.mp hc
have hH : IsHeap heap := is_heap_iff.mp hh
refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
· exact is_heap_iff.mpr (heappop_isHeap hC hH hne')
· show Converted.perm ((Converted.heappop heap).1 :: (Converted.heappop heap).2) heap = true
  exact perm_of_perm (heappop_perm heap hne')
· show ((Converted.heappop heap).2.length : Int) = (heap.length : Int) - 1
  rw [heappop_length heap hne']
  omega
· exact forall_pyRange_getItem (heappop_min_mem hC hH hne')

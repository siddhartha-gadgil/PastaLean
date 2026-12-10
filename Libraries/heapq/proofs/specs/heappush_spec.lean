intro hpre
simp only [pyTruthy, PyTruthy.truthy, pyAddList_eq] at hpre
obtain ⟨hc, hh⟩ := hpre
refine ⟨⟨?_, ?_⟩, ?_⟩
· exact is_heap_iff.mpr (heappush_isHeap (comparable_iff.mp hc) (is_heap_iff.mp hh))
· show Converted.perm (Converted.heappush heap item) (heap ++ [item]) = true
  exact perm_of_perm ((heappush_perm heap item).trans
    (List.perm_append_comm (l₁ := [item]) (l₂ := heap)))
· show ((Converted.heappush heap item).length : Int) = (heap.length : Int) + 1
  rw [heappush_length]
  push_cast
  ring

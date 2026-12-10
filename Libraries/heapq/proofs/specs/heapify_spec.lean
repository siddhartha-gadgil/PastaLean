intro hpre
refine ⟨⟨?_, ?_⟩, ?_⟩
· exact is_heap_iff.mpr (heapify_isHeap (comparable_iff.mp hpre))
· show Converted.perm (Converted.heapify x) x = true
  exact perm_of_perm (heapify_perm x)
· show ((Converted.heapify x).length : Int) = (x.length : Int)
  rw [heapify_length]

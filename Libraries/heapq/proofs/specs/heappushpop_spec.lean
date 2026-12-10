intro _
refine ⟨?_, ?_⟩
· show Converted.perm ((Converted.heappushpop heap item).1 :: (Converted.heappushpop heap item).2)
    (heap ++ [item]) = true
  exact perm_of_perm ((heappushpop_perm heap item).trans
    (List.perm_append_comm (l₁ := [item]) (l₂ := heap)))
· show ((Converted.heappushpop heap item).2.length : Int) = (heap.length : Int)
  rw [heappushpop_length heap item]

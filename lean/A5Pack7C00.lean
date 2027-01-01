import A5Packing
namespace A5.Pen.P7
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 7 p)
include h
theorem c2 (v1:p 0 2) : False:=by
  apply h.ban 0 [2,3,4,5,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v1,(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 6 (by decide))))⟩
theorem c16 (v4:p 0 5) : False:=by
  apply h.ban 0 [1,2,3,4,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.symm _ _ v4)⟩
theorem c128 (v7:p 1 3) : False:=by
  apply h.ban 0 [1,3,4,5,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v7,(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 6 (by decide))))⟩
theorem c516 (v2:p 0 3) (v9:p 1 5) : False:=by
  apply h.ban 0 [3,2,1,5,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v2,(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v9,(h.rim 5 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 6 (by decide))))⟩
theorem c1024 (v10:p 1 6) : False:=by
  apply h.ban 1 [2,3,4,5,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ v10)⟩
theorem c4096 (v12:p 2 4) : False:=by
  apply h.ban 0 [1,2,4,5,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v12,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 6 (by decide))))⟩
theorem c8196 (v2:p 0 3) (v13:p 2 5) : False:=by
  apply h.ban 0 [1,2,5,4,3] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v13,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ v2)⟩
theorem c8200 (v3:p 0 4) (v13:p 2 5) : False:=by
  apply h.ban 0 [4,3,2,5,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v13,(h.rim 5 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 6 (by decide))))⟩
theorem c16392 (v3:p 0 4) (v14:p 2 6) : False:=by
  apply h.ban 0 [1,2,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v14,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c16640 (v8:p 1 4) (v14:p 2 6) : False:=by
  apply h.ban 0 [1,4,3,2,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v8,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v14,(h.symm _ _ (h.symm _ _ (h.rim 6 (by decide))))⟩
theorem c65536 (v16:p 3 5) : False:=by
  apply h.ban 0 [1,2,3,5,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v16,(h.rim 5 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 6 (by decide))))⟩
theorem c131328 (v8:p 1 4) (v17:p 3 6) : False:=by
  apply h.ban 1 [2,3,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),v17,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v8)⟩
theorem c131584 (v9:p 1 5) (v17:p 3 6) : False:=by
  apply h.ban 0 [1,5,4,3,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v9,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v17,(h.symm _ _ (h.symm _ _ (h.rim 6 (by decide))))⟩
theorem c524288 (v19:p 4 6) : False:=by
  apply h.ban 0 [1,2,3,4,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v19,(h.symm _ _ (h.symm _ _ (h.rim 6 (by decide))))⟩
end A5.Pen.P7

import A5Packing
namespace A5.Pen.P6
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 6 p)
include h
theorem c2 (v1:p 0 2) : False:=by
  apply h.ban 0 [2,3,4,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v1,(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 5 (by decide))))⟩
theorem c8 (v3:p 0 4) : False:=by
  apply h.ban 0 [1,2,3,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.symm _ _ v3)⟩
theorem c64 (v6:p 1 3) : False:=by
  apply h.ban 0 [1,3,4,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v6,(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 5 (by decide))))⟩
theorem c256 (v8:p 1 5) : False:=by
  apply h.ban 1 [2,3,4,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.symm _ _ v8)⟩
theorem c1024 (v10:p 2 4) : False:=by
  apply h.ban 0 [1,2,4,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v10,(h.rim 4 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 5 (by decide))))⟩
theorem c8192 (v13:p 3 5) : False:=by
  apply h.ban 0 [1,2,3,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v13,(h.symm _ _ (h.symm _ _ (h.rim 5 (by decide))))⟩
end A5.Pen.P6

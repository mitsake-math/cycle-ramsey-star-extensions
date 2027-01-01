import A5Packing
namespace A5.Pen.P4
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 4 p)
include h
theorem c2 (v1:p 0 2) : False:=by
  apply h.ban 0 [1,2] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.symm _ _ v1)⟩
theorem c16 (v4:p 1 3) : False:=by
  apply h.ban 0 [1,3] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v4,(h.symm _ _ (h.symm _ _ (h.rim 3 (by decide))))⟩
end A5.Pen.P4

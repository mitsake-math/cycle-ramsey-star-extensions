import A5Pack10C01
namespace A5.Pen.P10
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 10 p)
include h
theorem c274877915136 (v13:p 1 6) (v38:p 5 9) : False:=by
  apply h.ban 1 [2,3,4,5,9,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v38,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v13)⟩
theorem c274878955528 (v3:p 0 4) (v20:p 2 6) (v38:p 5 9) : False:=by
  apply h.ban 0 [1,2,6,7,8,9,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v20,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v38),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c274880004100 (v2:p 0 3) (v21:p 2 7) (v38:p 5 9) : False:=by
  apply h.ban 0 [1,2,7,8,9,5,4,3] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v21,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v38),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ v2)⟩
theorem c274945015824 (v4:p 0 5) (v26:p 3 6) (v38:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,6,7,8,9,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v26,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v38),(h.symm _ _ v4)⟩
theorem c275146342400 (v28:p 3 8) (v38:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,8,7,6,5,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v28,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v38,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c279172874240 (v32:p 4 7) (v38:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,4,7,6,5,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v32,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v38,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c292057808896 (v15:p 1 8) (v34:p 4 9) (v38:p 5 9) : False:=by
  apply h.ban 1 [2,3,4,9,5,6,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v34,(h.symm _ _ v38),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v15)⟩
theorem c1099511627776 (v40:p 6 8) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v40,(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c2199023271936 (v14:p 1 7) (v41:p 6 9) : False:=by
  apply h.ban 1 [2,3,4,5,6,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v41,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v14)⟩
theorem c2199023288328 (v3:p 0 4) (v15:p 1 8) (v41:p 6 9) : False:=by
  apply h.ban 0 [4,3,2,1,8,7,6,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v15,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v41,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c2199027451904 (v11:p 1 4) (v22:p 2 8) (v41:p 6 9) : False:=by
  apply h.ban 0 [1,4,3,2,8,7,6,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v11,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v22,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v41,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c2199291695104 (v12:p 1 5) (v28:p 3 8) (v41:p 6 9) : False:=by
  apply h.ban 0 [1,5,4,3,8,7,6,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v12,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v28,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v41,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c2203452440576 (v27:p 3 7) (v32:p 4 7) (v41:p 6 9) : False:=by
  apply h.ban 0 [1,2,3,7,4,5,6,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v27,(h.symm _ _ v32),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v41,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c2207613190144 (v33:p 4 8) (v41:p 6 9) : False:=by
  apply h.ban 0 [1,2,3,4,8,7,6,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v33,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v41,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c8796093022208 (v43:p 7 9) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v43,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
end A5.Pen.P10

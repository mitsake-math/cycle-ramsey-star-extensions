import A5Pack11C01
namespace A5.Pen.P11
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 11 p)
include h
theorem c549764202624 (v7:p 0 8) (v23:p 2 7) (v39:p 4 10) : False:=by
  apply h.ban 0 [1,2,7,6,5,4,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v23,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v39,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v7)⟩
theorem c549789368320 (v25:p 2 9) (v39:p 4 10) : False:=by
  apply h.ban 0 [1,2,9,8,7,6,5,4,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v25,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v39,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c550292684808 (v3:p 0 4) (v29:p 3 6) (v39:p 4 10) : False:=by
  apply h.ban 0 [1,2,3,6,7,8,9,10,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v29,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v39),(h.symm _ _ v3)⟩
theorem c551903297536 (v31:p 3 8) (v39:p 4 10) : False:=by
  apply h.ban 0 [1,2,3,8,7,6,5,4,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v31,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v39,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c2199023255552 (v41:p 5 7) : False:=by
  apply h.ban 0 [1,2,3,4,5,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v41,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c4399120252928 (v30:p 3 7) (v42:p 5 8) : False:=by
  apply h.ban 0 [1,2,3,7,6,5,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v30,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v42,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c8796093038656 (v6:p 0 7) (v14:p 1 6) (v43:p 5 9) : False:=by
  apply h.ban 0 [7,6,1,2,3,4,5,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v6,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v14),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v43,(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c8798240505856 (v31:p 3 8) (v43:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,8,7,6,5,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v31,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v43,(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c8864812498944 (v36:p 4 7) (v43:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,4,7,6,5,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v36,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v43,(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c17592186044480 (v6:p 0 7) (v44:p 5 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,10,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v44,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v6)⟩
theorem c17592186060800 (v14:p 1 6) (v44:p 5 10) : False:=by
  apply h.ban 1 [2,3,4,5,10,9,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v44,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v14)⟩
theorem c17592190238728 (v3:p 0 4) (v22:p 2 6) (v44:p 5 10) : False:=by
  apply h.ban 0 [1,2,6,7,8,9,10,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v22,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v44),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c17592219598856 (v3:p 0 4) (v25:p 2 9) (v44:p 5 10) : False:=by
  apply h.ban 0 [4,3,2,9,8,7,6,5,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v25,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v44,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c17596481011712 (v32:p 3 9) (v44:p 5 10) : False:=by
  apply h.ban 0 [1,2,3,9,8,7,6,5,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v32,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v44,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c17729624997888 (v37:p 4 8) (v44:p 5 10) : False:=by
  apply h.ban 0 [1,2,3,4,8,7,6,5,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v37,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v44,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c70368744177664 (v46:p 6 8) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v46,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c140737488355392 (v6:p 0 7) (v47:p 6 9) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v47,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v6)⟩
theorem c140874927308800 (v37:p 4 8) (v47:p 6 9) : False:=by
  apply h.ban 0 [1,2,3,4,8,7,6,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v37,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v47,(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c158329674465280 (v16:p 1 8) (v44:p 5 10) (v47:p 6 9) : False:=by
  apply h.ban 1 [2,3,4,5,10,9,6,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v44,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v47),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v16)⟩
theorem c158330748141568 (v30:p 3 7) (v44:p 5 10) (v47:p 6 9) : False:=by
  apply h.ban 0 [1,2,3,7,8,9,6,5,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v30,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v47),(h.symm _ _ (h.rim 5 (by decide))),v44,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c281474976710784 (v7:p 0 8) (v48:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v48,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v7)⟩
theorem c281476067229696 (v24:p 2 8) (v30:p 3 7) (v48:p 6 10) : False:=by
  apply h.ban 0 [1,2,8,7,3,4,5,6,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v24,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v30),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v48,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c281749854617600 (v38:p 4 9) (v48:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,9,8,7,6,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v38,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v48,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c285873023221760 (v42:p 5 8) (v48:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,8,7,6,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v42,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v48,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c1125899906842624 (v50:p 7 9) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v50,(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c2251799813750784 (v16:p 1 8) (v51:p 7 10) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v51,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v16)⟩
theorem c2251799847370752 (v17:p 1 9) (v25:p 2 9) (v51:p 7 10) : False:=by
  apply h.ban 0 [1,9,2,3,4,5,6,7,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v17,(h.symm _ _ v25),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v51,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c2251801961172992 (v12:p 1 4) (v31:p 3 8) (v51:p 7 10) : False:=by
  apply h.ban 1 [2,3,8,9,10,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),v31,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v51),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v12)⟩
theorem c2252078986559488 (v32:p 3 9) (v38:p 4 9) (v51:p 7 10) : False:=by
  apply h.ban 0 [1,2,3,9,4,5,6,7,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v32,(h.symm _ _ v38),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v51,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c2260595906707456 (v43:p 5 9) (v51:p 7 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,9,8,7,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v43,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v51,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c9007199254740992 (v53:p 8 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v53,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
end A5.Pen.P11

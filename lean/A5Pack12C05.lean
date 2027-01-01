import A5Pack12C04
namespace A5.Pen.P12
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 12 p)
include h
theorem c18014398543036420 (v2:p 0 3) (v25:p 2 7) (v54:p 6 10) : False:=by
  apply h.ban 0 [1,2,7,8,9,10,6,5,4,3] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v25,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v54),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ v2)⟩
theorem c18014398643707904 (v13:p 1 4) (v27:p 2 9) (v54:p 6 10) : False:=by
  apply h.ban 0 [1,4,3,2,9,8,7,6,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v13,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v27,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v54,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c18014415697739776 (v23:p 2 5) (v34:p 3 8) (v54:p 6 10) : False:=by
  apply h.ban 0 [1,2,5,4,3,8,7,6,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v23,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v34,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v54,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c18018796555993088 (v42:p 4 9) (v54:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,9,8,7,6,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v42,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v54,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c18031990695526656 (v8:p 0 9) (v44:p 4 11) (v54:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,11,10,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v44,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v54),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v8)⟩
theorem c18032007875395584 (v34:p 3 8) (v44:p 4 11) (v54:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,8,9,10,6,5,4,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v34,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v54),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v44,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c18155135997837312 (v47:p 5 8) (v54:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,8,7,6,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v47,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v54,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c18295873486192768 (v7:p 0 8) (v48:p 5 9) (v54:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,9,10,6,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v48,(h.rim 9 (by decide)),(h.symm _ _ v54),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v7)⟩
theorem c19140298416324736 (v7:p 0 8) (v50:p 5 11) (v54:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,11,10,6,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v50,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v54),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v7)⟩
theorem c36028797018964096 (v7:p 0 8) (v55:p 6 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,11,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v55,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v7)⟩
theorem c36028797019029504 (v16:p 1 7) (v55:p 6 11) : False:=by
  apply h.ban 1 [2,3,4,5,6,11,10,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v55,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v16)⟩
theorem c36028797153198080 (v14:p 1 5) (v27:p 2 9) (v55:p 6 11) : False:=by
  apply h.ban 0 [1,5,4,3,2,9,8,7,6,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v14,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v27,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v55,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c36028805743116288 (v27:p 2 9) (v33:p 3 7) (v55:p 6 11) : False:=by
  apply h.ban 0 [1,2,9,8,7,3,4,5,6,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v27,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v33),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v55,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c36029896530591776 (v5:p 0 6) (v40:p 4 7) (v55:p 6 11) : False:=by
  apply h.ban 0 [1,2,3,4,7,8,9,10,11,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v40,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v55),(h.symm _ _ v5)⟩
theorem c36029896799027200 (v28:p 2 10) (v40:p 4 7) (v55:p 6 11) : False:=by
  apply h.ban 0 [1,2,10,9,8,7,4,5,6,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v28,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v40),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v55,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c36031064761696256 (v36:p 3 10) (v41:p 4 8) (v55:p 6 11) : False:=by
  apply h.ban 0 [1,2,3,10,9,8,4,5,6,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v36,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v41),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v55,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c36037593111986176 (v43:p 4 10) (v55:p 6 11) : False:=by
  apply h.ban 0 [1,2,3,4,10,9,8,7,6,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v43,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v55,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c36169534507581440 (v18:p 1 9) (v47:p 5 8) (v55:p 6 11) : False:=by
  apply h.ban 1 [2,3,4,5,8,7,6,11,10,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v47,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v55,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v18)⟩
theorem c36310271995674624 (v48:p 5 9) (v55:p 6 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,9,8,7,6,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v48,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v55,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c144115188075855872 (v57:p 7 9) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v57,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c288230376151711872 (v7:p 0 8) (v58:p 7 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v58,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v7)⟩
theorem c288230376151974144 (v8:p 0 9) (v18:p 1 9) (v58:p 7 10) : False:=by
  apply h.ban 0 [9,1,2,3,4,5,6,7,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v8,(h.symm _ _ v18),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v58,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c288230376285929504 (v5:p 0 6) (v27:p 2 9) (v58:p 7 10) : False:=by
  apply h.ban 0 [6,5,4,3,2,9,8,7,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v27,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v58,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c288230393331580936 (v3:p 0 4) (v34:p 3 8) (v58:p 7 10) : False:=by
  apply h.ban 0 [1,2,3,8,9,10,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v34,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v58),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c288230410645667840 (v27:p 2 9) (v35:p 3 9) (v58:p 7 10) : False:=by
  apply h.ban 0 [1,2,9,3,4,5,6,7,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v27,(h.symm _ _ v35),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v58,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c288230513590796288 (v17:p 1 8) (v37:p 3 11) (v58:p 7 10) : False:=by
  apply h.ban 0 [1,8,9,10,7,6,5,4,3,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v17,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v58),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v37,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c288232575309185024 (v27:p 2 9) (v41:p 4 8) (v58:p 7 10) : False:=by
  apply h.ban 0 [1,2,9,8,4,5,6,7,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v27,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v41),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v58,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c288247968404865024 (v26:p 2 8) (v44:p 4 11) (v58:p 7 10) : False:=by
  apply h.ban 0 [1,2,8,9,10,7,6,5,4,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v26,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v58),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v44,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c288371113640067104 (v5:p 0 6) (v47:p 5 8) (v58:p 7 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,8,9,10,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v47,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v58),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v5)⟩
theorem c288511851128422400 (v48:p 5 9) (v58:p 7 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,9,8,7,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v48,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v58,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c576460752303423744 (v8:p 0 9) (v59:p 7 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,11,10,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v59,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v8)⟩
theorem c576460752303554560 (v17:p 1 8) (v59:p 7 11) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,11,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v59,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v17)⟩
end A5.Pen.P12

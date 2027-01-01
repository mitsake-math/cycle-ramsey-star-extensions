import A5Pack13C02
namespace A5.Pen.P13
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 13 p)
include h
theorem c140737555988480 (v19:p 1 9) (v26:p 2 6) (v47:p 4 10) : False:=by
  apply h.ban 0 [1,9,8,7,6,2,3,4,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v19,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v26),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v47,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c140738025226240 (v29:p 2 9) (v47:p 4 10) : False:=by
  apply h.ban 0 [1,2,9,8,7,6,5,4,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v29,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v47,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c140874927308800 (v37:p 3 8) (v47:p 4 10) : False:=by
  apply h.ban 0 [1,2,3,8,7,6,5,4,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v37,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v47,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c281474976710672 (v4:p 0 5) (v48:p 4 11) : False:=by
  apply h.ban 0 [1,2,3,4,11,10,9,8,7,6,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v48,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v4)⟩
theorem c281475010789376 (v19:p 1 9) (v25:p 2 5) (v48:p 4 11) : False:=by
  apply h.ban 0 [1,9,8,7,6,5,2,3,4,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v19,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v25),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v48,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c281475513614336 (v15:p 1 5) (v29:p 2 9) (v48:p 4 11) : False:=by
  apply h.ban 0 [1,5,6,7,8,9,2,3,4,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v29),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v48,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c281476050452480 (v30:p 2 10) (v48:p 4 11) : False:=by
  apply h.ban 0 [1,2,10,9,8,7,6,5,4,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v30,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v48,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c281749854617600 (v38:p 3 9) (v48:p 4 11) : False:=by
  apply h.ban 0 [1,2,3,9,8,7,6,5,4,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v38,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v48,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c562949953421344 (v5:p 0 6) (v49:p 4 12) : False:=by
  apply h.ban 0 [1,2,3,4,12,11,10,9,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v49,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v5)⟩
theorem c562949953454080 (v15:p 1 5) (v49:p 4 12) : False:=by
  apply h.ban 1 [2,3,4,12,11,10,9,8,7,6,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v49,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v15)⟩
theorem c562950020530180 (v2:p 0 3) (v26:p 2 6) (v49:p 4 12) : False:=by
  apply h.ban 0 [1,2,6,7,8,9,10,11,12,4,3] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v26,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v49),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ v2)⟩
theorem c562952100904960 (v31:p 2 11) (v49:p 4 12) : False:=by
  apply h.ban 0 [1,2,11,10,9,8,7,6,5,4,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v31,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v49,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c562984313159808 (v7:p 0 8) (v35:p 3 6) (v49:p 4 12) : False:=by
  apply h.ban 0 [1,2,3,6,5,4,12,11,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v35,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v49,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v7)⟩
theorem c562984313290752 (v17:p 1 7) (v35:p 3 6) (v49:p 4 12) : False:=by
  apply h.ban 1 [2,3,6,5,4,12,11,10,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),v35,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v49,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v17)⟩
theorem c563087392899072 (v19:p 1 9) (v37:p 3 8) (v49:p 4 12) : False:=by
  apply h.ban 1 [2,3,8,7,6,5,4,12,11,10,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),v37,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v49,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v19)⟩
theorem c563499709235200 (v39:p 3 10) (v49:p 4 12) : False:=by
  apply h.ban 0 [1,2,3,10,9,8,7,6,5,4,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v39,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v49,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c2251799813685248 (v51:p 5 7) : False:=by
  apply h.ban 0 [1,2,3,4,5,7,8,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v51,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c4503599627436064 (v5:p 0 6) (v16:p 1 6) (v52:p 5 8) : False:=by
  apply h.ban 0 [6,1,2,3,4,5,8,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.symm _ _ v16),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v52,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c4503599761719296 (v17:p 1 7) (v27:p 2 7) (v52:p 5 8) : False:=by
  apply h.ban 0 [1,7,2,3,4,5,8,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v17,(h.symm _ _ v27),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v52,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c4503634054217728 (v26:p 2 6) (v35:p 3 6) (v52:p 5 8) : False:=by
  apply h.ban 0 [1,2,6,3,4,5,8,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v26,(h.symm _ _ v35),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v52,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c4503668346847232 (v36:p 3 7) (v52:p 5 8) : False:=by
  apply h.ban 0 [1,2,3,7,6,5,8,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v36,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v52,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c4503874505342976 (v16:p 1 6) (v38:p 3 9) (v52:p 5 8) : False:=by
  apply h.ban 0 [1,6,7,8,5,4,3,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v16,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v52),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v38,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c4505798650626112 (v6:p 0 7) (v41:p 3 12) (v52:p 5 8) : False:=by
  apply h.ban 0 [1,2,3,12,11,10,9,8,5,6,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v41,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v52),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.symm _ _ v6)⟩
theorem c4644371475464192 (v35:p 3 6) (v47:p 4 10) (v52:p 5 8) : False:=by
  apply h.ban 0 [1,2,3,6,7,8,5,4,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v35,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v52),(h.symm _ _ (h.rim 4 (by decide))),v47,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c9007233748697088 (v27:p 2 7) (v35:p 3 6) (v53:p 5 9) : False:=by
  apply h.ban 0 [1,2,7,6,3,4,5,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v27,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v35),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v53,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c9007336693694464 (v37:p 3 8) (v53:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,8,7,6,5,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v37,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v53,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c9024791440785408 (v44:p 4 7) (v53:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,4,7,6,5,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v44,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v53,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c18014398509547648 (v7:p 0 8) (v16:p 1 6) (v54:p 5 10) : False:=by
  apply h.ban 0 [8,7,6,1,2,3,4,5,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v7,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v16),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v54,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c18014432869744640 (v19:p 1 9) (v35:p 3 6) (v54:p 5 10) : False:=by
  apply h.ban 0 [1,9,8,7,6,3,4,5,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v19,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v35),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v54,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c18014673387388928 (v38:p 3 9) (v54:p 5 10) : False:=by
  apply h.ban 0 [1,2,3,9,8,7,6,5,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v38,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v54,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c18016597532737792 (v8:p 0 9) (v41:p 3 12) (v54:p 5 10) : False:=by
  apply h.ban 0 [1,2,3,12,11,10,5,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v41,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v54),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v8)⟩
theorem c18049582881570816 (v45:p 4 8) (v54:p 5 10) : False:=by
  apply h.ban 0 [1,2,3,4,8,7,6,5,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v45,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v54,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
end A5.Pen.P13

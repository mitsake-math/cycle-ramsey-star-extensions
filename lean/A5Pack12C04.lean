import A5Pack12C03
namespace A5.Pen.P12
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 12 p)
include h
theorem c562954248388616 (v3:p 0 4) (v32:p 3 6) (v49:p 5 10) : False:=by
  apply h.ban 0 [1,2,3,6,7,8,9,10,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v32,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v49),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c562954248650752 (v18:p 1 9) (v32:p 3 6) (v49:p 5 10) : False:=by
  apply h.ban 0 [1,9,8,7,6,3,4,5,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v18,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v32),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v49,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c562984313159680 (v35:p 3 9) (v49:p 5 10) : False:=by
  apply h.ban 0 [1,2,3,9,8,7,6,5,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v35,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v49,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c563087425929216 (v25:p 2 7) (v37:p 3 11) (v49:p 5 10) : False:=by
  apply h.ban 0 [1,2,7,8,9,10,5,4,3,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v25,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v49),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v37,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c564049465049216 (v7:p 0 8) (v40:p 4 7) (v49:p 5 10) : False:=by
  apply h.ban 0 [1,2,3,4,7,6,5,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v40,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v49,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v7)⟩
theorem c565148976676864 (v41:p 4 8) (v49:p 5 10) : False:=by
  apply h.ban 0 [1,2,3,4,8,7,6,5,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v41,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v49,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c580542156242944 (v24:p 2 6) (v44:p 4 11) (v49:p 5 10) : False:=by
  apply h.ban 0 [1,2,6,7,8,9,10,5,4,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v24,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v49),(h.symm _ _ (h.rim 4 (by decide))),v44,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c1125899906842688 (v6:p 0 7) (v50:p 5 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,11,10,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v50,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v6)⟩
theorem c1125899906875392 (v15:p 1 6) (v50:p 5 11) : False:=by
  apply h.ban 1 [2,3,4,5,11,10,9,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v50,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v15)⟩
theorem c1125899907104776 (v3:p 0 4) (v18:p 1 9) (v50:p 5 11) : False:=by
  apply h.ban 0 [4,3,2,1,9,8,7,6,5,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v18,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v50,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c1125899907104800 (v5:p 0 6) (v18:p 1 9) (v50:p 5 11) : False:=by
  apply h.ban 0 [6,7,8,9,1,2,3,4,5,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v18),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v50,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c1125899907366916 (v2:p 0 3) (v19:p 1 10) (v50:p 5 11) : False:=by
  apply h.ban 0 [3,2,1,10,9,8,7,6,5,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v2,(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v19,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v50,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c1125900041068544 (v13:p 1 4) (v27:p 2 9) (v50:p 5 11) : False:=by
  apply h.ban 0 [1,4,3,2,9,8,7,6,5,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v13,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v27,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v50,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c1125900175278112 (v5:p 0 6) (v28:p 2 10) (v50:p 5 11) : False:=by
  apply h.ban 0 [6,7,8,9,10,2,3,4,5,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v28),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v50,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c1125904201809936 (v4:p 0 5) (v32:p 3 6) (v50:p 5 11) : False:=by
  apply h.ban 0 [1,2,3,6,7,8,9,10,11,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v32,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v50),(h.symm _ _ v4)⟩
theorem c1125917086712064 (v8:p 0 9) (v34:p 3 8) (v50:p 5 11) : False:=by
  apply h.ban 0 [1,2,3,8,7,6,5,11,10,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v34,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v50,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v8)⟩
theorem c1125968626319360 (v36:p 3 10) (v50:p 5 11) : False:=by
  apply h.ban 0 [1,2,3,10,9,8,7,6,5,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v36,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v50,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c1130297953353728 (v42:p 4 9) (v50:p 5 11) : False:=by
  apply h.ban 0 [1,2,3,4,9,8,7,6,5,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v42,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v50,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c1134695999864960 (v7:p 0 8) (v43:p 4 10) (v50:p 5 11) : False:=by
  apply h.ban 0 [1,2,3,4,10,11,5,6,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v43,(h.rim 10 (by decide)),(h.symm _ _ v50),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v7)⟩
theorem c1689949371891712 (v40:p 4 7) (v49:p 5 10) (v50:p 5 11) : False:=by
  apply h.ban 0 [1,2,3,4,7,8,9,10,5,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v40,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v49),v50,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c4503599627370496 (v52:p 6 8) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,8,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v52,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c9007199321980928 (v17:p 1 8) (v26:p 2 8) (v53:p 6 9) : False:=by
  apply h.ban 0 [1,8,2,3,4,5,6,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v17,(h.symm _ _ v26),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v53,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c9007199523176512 (v6:p 0 7) (v28:p 2 10) (v53:p 6 9) : False:=by
  apply h.ban 0 [7,8,9,6,5,4,3,2,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v6,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v53),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v28,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c9007216434626560 (v14:p 1 5) (v34:p 3 8) (v53:p 6 9) : False:=by
  apply h.ban 0 [1,5,4,3,8,7,6,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v14,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v34,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v53,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c9007216501719040 (v26:p 2 8) (v34:p 3 8) (v53:p 6 9) : False:=by
  apply h.ban 0 [1,2,8,3,4,5,6,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v26,(h.symm _ _ v34),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v53,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c9007267974283264 (v16:p 1 7) (v36:p 3 10) (v53:p 6 9) : False:=by
  apply h.ban 0 [1,7,8,9,6,5,4,3,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v16,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v53),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v36,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c9008307356303360 (v33:p 3 7) (v40:p 4 7) (v53:p 6 9) : False:=by
  apply h.ban 0 [1,2,3,7,4,5,6,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v33,(h.symm _ _ v40),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v53,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c9009398277996544 (v41:p 4 8) (v53:p 6 9) : False:=by
  apply h.ban 0 [1,2,3,4,8,7,6,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v41,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v53,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c18014398509482048 (v6:p 0 7) (v54:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,10,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v54,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v6)⟩
theorem c18014398509547648 (v7:p 0 8) (v16:p 1 7) (v54:p 6 10) : False:=by
  apply h.ban 0 [8,7,1,2,3,4,5,6,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v7,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v16),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v54,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c18014398509744136 (v3:p 0 4) (v18:p 1 9) (v54:p 6 10) : False:=by
  apply h.ban 0 [4,3,2,1,9,8,7,6,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v18,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v54,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c18014398509744256 (v7:p 0 8) (v18:p 1 9) (v54:p 6 10) : False:=by
  apply h.ban 0 [8,9,1,2,3,4,5,6,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v7,(h.rim 8 (by decide)),(h.symm _ _ v18),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v54,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
end A5.Pen.P12

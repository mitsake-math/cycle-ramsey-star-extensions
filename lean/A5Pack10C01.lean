import A5Pack10C00
namespace A5.Pen.P10
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 10 p)
include h
theorem c269484032 (v20:p 2 6) (v28:p 3 8) : False:=by
  apply h.ban 0 [1,2,6,5,4,3,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v20,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v28,(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c276824096 (v5:p 0 6) (v23:p 2 9) (v28:p 3 8) : False:=by
  apply h.ban 0 [1,2,9,8,3,4,5,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v23,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v28),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ v5)⟩
theorem c536870928 (v4:p 0 5) (v29:p 3 9) : False:=by
  apply h.ban 0 [1,2,3,9,8,7,6,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v29,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v4)⟩
theorem c536872960 (v11:p 1 4) (v29:p 3 9) : False:=by
  apply h.ban 1 [2,3,9,8,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),v29,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v11)⟩
theorem c536903680 (v15:p 1 8) (v29:p 3 9) : False:=by
  apply h.ban 0 [1,8,7,6,5,4,3,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v29,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c537395204 (v2:p 0 3) (v19:p 2 5) (v29:p 3 9) : False:=by
  apply h.ban 0 [1,2,5,6,7,8,9,3] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v19,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v29),(h.symm _ _ v2)⟩
theorem c537919496 (v3:p 0 4) (v20:p 2 6) (v29:p 3 9) : False:=by
  apply h.ban 0 [1,2,6,7,8,9,3,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v20,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v29),(h.rim 3 (by decide)),(h.symm _ _ v3)⟩
theorem c538968064 (v21:p 2 7) (v29:p 3 9) : False:=by
  apply h.ban 0 [1,2,7,6,5,4,3,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v21,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v29,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c545259584 (v6:p 0 7) (v23:p 2 9) (v29:p 3 9) : False:=by
  apply h.ban 0 [1,2,9,3,4,5,6,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v23,(h.symm _ _ v29),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.symm _ _ v6)⟩
theorem c2147483648 (v31:p 4 6) : False:=by
  apply h.ban 0 [1,2,3,4,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v31,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c4295495680 (v12:p 1 5) (v19:p 2 5) (v32:p 4 7) : False:=by
  apply h.ban 0 [1,5,2,3,4,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v12,(h.symm _ _ v19),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v32,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c4296015872 (v20:p 2 6) (v32:p 4 7) : False:=by
  apply h.ban 0 [1,2,6,5,4,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v20,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v32,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c4299161616 (v4:p 0 5) (v22:p 2 8) (v32:p 4 7) : False:=by
  apply h.ban 0 [5,6,7,4,3,2,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v4,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.symm _ _ v32),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v22,(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c8589934608 (v4:p 0 5) (v33:p 4 8) : False:=by
  apply h.ban 0 [1,2,3,4,8,7,6,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v33,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v4)⟩
theorem c8592031744 (v21:p 2 7) (v33:p 4 8) : False:=by
  apply h.ban 0 [1,2,7,6,5,4,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v21,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v33,(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c8657043456 (v26:p 3 6) (v33:p 4 8) : False:=by
  apply h.ban 0 [1,2,3,6,5,4,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v26,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v33,(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c8858370112 (v6:p 0 7) (v28:p 3 8) (v33:p 4 8) : False:=by
  apply h.ban 0 [1,2,3,8,4,5,6,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v28,(h.symm _ _ v33),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.symm _ _ v6)⟩
theorem c17179869216 (v5:p 0 6) (v34:p 4 9) : False:=by
  apply h.ban 0 [1,2,3,4,9,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v34,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v5)⟩
theorem c17179873280 (v12:p 1 5) (v34:p 4 9) : False:=by
  apply h.ban 1 [2,3,4,9,8,7,6,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v34,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v12)⟩
theorem c17180917824 (v6:p 0 7) (v20:p 2 6) (v34:p 4 9) : False:=by
  apply h.ban 0 [1,2,6,5,4,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v20,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v34,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v6)⟩
theorem c17184063488 (v22:p 2 8) (v34:p 4 9) : False:=by
  apply h.ban 0 [1,2,8,7,6,5,4,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v22,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v34,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c17246978056 (v3:p 0 4) (v26:p 3 6) (v34:p 4 9) : False:=by
  apply h.ban 0 [1,2,3,6,7,8,9,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v26,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v34),(h.symm _ _ v3)⟩
theorem c17246994432 (v14:p 1 7) (v26:p 3 6) (v34:p 4 9) : False:=by
  apply h.ban 1 [2,3,6,5,4,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),v26,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v34,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v14)⟩
theorem c17314086912 (v27:p 3 7) (v34:p 4 9) : False:=by
  apply h.ban 0 [1,2,3,7,6,5,4,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v27,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v34,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c25770328064 (v19:p 2 5) (v33:p 4 8) (v34:p 4 9) : False:=by
  apply h.ban 0 [1,2,5,6,7,8,4,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v19,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v33),v34,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c68719476736 (v36:p 5 7) : False:=by
  apply h.ban 0 [1,2,3,4,5,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v36,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c137438953504 (v5:p 0 6) (v37:p 5 8) : False:=by
  apply h.ban 0 [1,2,3,4,5,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v37,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v5)⟩
theorem c137438969920 (v6:p 0 7) (v14:p 1 7) (v37:p 5 8) : False:=by
  apply h.ban 0 [7,1,2,3,4,5,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v6,(h.symm _ _ v14),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v37,(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c137440010240 (v13:p 1 6) (v20:p 2 6) (v37:p 5 8) : False:=by
  apply h.ban 0 [1,6,2,3,4,5,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v13,(h.symm _ _ v20),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v37,(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c137573171200 (v27:p 3 7) (v37:p 5 8) : False:=by
  apply h.ban 0 [1,2,3,7,6,5,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v27,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v37,(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c137975832576 (v13:p 1 6) (v29:p 3 9) (v37:p 5 8) : False:=by
  apply h.ban 0 [1,6,7,8,5,4,3,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v13,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v37),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v29,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c274877907008 (v6:p 0 7) (v38:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,4,5,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v38,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v6)⟩
end A5.Pen.P10

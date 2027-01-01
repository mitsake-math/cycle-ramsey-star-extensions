import A5Pack12C00
namespace A5.Pen.P12
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 12 p)
include h
theorem c268697608 (v3:p 0 4) (v18:p 1 9) (v28:p 2 10) : False:=by
  apply h.ban 0 [4,5,6,7,8,9,1,2,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v18),(h.rim 1 (by decide)),v28,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c536870920 (v3:p 0 4) (v29:p 2 11) : False:=by
  apply h.ban 0 [1,2,11,10,9,8,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v29,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c536871296 (v7:p 0 8) (v8:p 0 9) (v29:p 2 11) : False:=by
  apply h.ban 0 [8,7,6,5,4,3,2,11,10,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v7,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v29,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v8)⟩
theorem c536879136 (v5:p 0 6) (v13:p 1 4) (v29:p 2 11) : False:=by
  apply h.ban 0 [1,4,3,2,11,10,9,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v13,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v29,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v5)⟩
theorem c536895488 (v13:p 1 4) (v14:p 1 5) (v29:p 2 11) : False:=by
  apply h.ban 1 [4,3,2,11,10,9,8,7,6,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v13,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v29,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v14)⟩
theorem c536903808 (v7:p 0 8) (v15:p 1 6) (v29:p 2 11) : False:=by
  apply h.ban 0 [1,6,5,4,3,2,11,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v29,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v7)⟩
theorem c537067520 (v16:p 1 7) (v17:p 1 8) (v29:p 2 11) : False:=by
  apply h.ban 1 [7,6,5,4,3,2,11,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v16,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v29,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v17)⟩
theorem c537133056 (v18:p 1 9) (v29:p 2 11) : False:=by
  apply h.ban 0 [1,9,8,7,6,5,4,3,2,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v18,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v29,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c2147483648 (v31:p 3 5) : False:=by
  apply h.ban 0 [1,2,3,5,6,7,8,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v31,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c4294983680 (v14:p 1 5) (v32:p 3 6) : False:=by
  apply h.ban 0 [1,5,4,3,6,7,8,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v14,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v32,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c4328521736 (v3:p 0 4) (v25:p 2 7) (v32:p 3 6) : False:=by
  apply h.ban 0 [4,5,6,3,2,7,8,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ v32),(h.symm _ _ (h.rim 2 (by decide))),v25,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c4563402768 (v4:p 0 5) (v28:p 2 10) (v32:p 3 6) : False:=by
  apply h.ban 0 [1,2,10,9,8,7,6,3,4,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v28,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v32),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.symm _ _ v4)⟩
theorem c8589967360 (v15:p 1 6) (v33:p 3 7) : False:=by
  apply h.ban 0 [1,6,5,4,3,7,8,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v33,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c8590196744 (v3:p 0 4) (v18:p 1 9) (v33:p 3 7) : False:=by
  apply h.ban 0 [4,5,6,7,3,2,1,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.symm _ _ v33),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v18,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c8598323200 (v23:p 2 5) (v33:p 3 7) : False:=by
  apply h.ban 0 [1,2,5,4,3,7,8,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v23,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v33,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c8858370080 (v5:p 0 6) (v28:p 2 10) (v33:p 3 7) : False:=by
  apply h.ban 0 [1,2,10,9,8,7,3,4,5,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v28,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v33),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ v5)⟩
theorem c9126805520 (v4:p 0 5) (v29:p 2 11) (v33:p 3 7) : False:=by
  apply h.ban 0 [1,2,11,10,9,8,7,3,4,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v29,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v33),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.symm _ _ v4)⟩
theorem c12884910080 (v13:p 1 4) (v32:p 3 6) (v33:p 3 7) : False:=by
  apply h.ban 0 [1,4,5,6,3,7,8,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v13,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ v32),v33,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c17179934720 (v16:p 1 7) (v34:p 3 8) : False:=by
  apply h.ban 0 [1,7,6,5,4,3,8,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v16,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v34,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c17180131344 (v4:p 0 5) (v18:p 1 9) (v34:p 3 8) : False:=by
  apply h.ban 0 [5,6,7,8,3,2,1,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v4,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v34),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v18,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c17196646400 (v24:p 2 6) (v34:p 3 8) : False:=by
  apply h.ban 0 [1,2,6,5,4,3,8,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v24,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v34,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c17716740128 (v5:p 0 6) (v29:p 2 11) (v34:p 3 8) : False:=by
  apply h.ban 0 [1,2,11,10,9,8,3,4,5,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v29,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v34),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ v5)⟩
theorem c34359869440 (v17:p 1 8) (v35:p 3 9) : False:=by
  apply h.ban 0 [1,8,7,6,5,4,3,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v17,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v35,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c34393292800 (v25:p 2 7) (v35:p 3 9) : False:=by
  apply h.ban 0 [1,2,7,6,5,4,3,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v25,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v35,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c34628173952 (v7:p 0 8) (v28:p 2 10) (v35:p 3 9) : False:=by
  apply h.ban 0 [1,2,10,9,3,4,5,6,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v28,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v35),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v7)⟩
theorem c34896609344 (v6:p 0 7) (v29:p 2 11) (v35:p 3 9) : False:=by
  apply h.ban 0 [1,2,11,10,9,3,4,5,6,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v29,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v35),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.symm _ _ v6)⟩
theorem c68719476744 (v3:p 0 4) (v36:p 3 10) : False:=by
  apply h.ban 0 [1,2,3,10,9,8,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v36,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c68719738880 (v18:p 1 9) (v36:p 3 10) : False:=by
  apply h.ban 0 [1,9,8,7,6,5,4,3,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v18,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v36,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c68727865376 (v5:p 0 6) (v23:p 2 5) (v36:p 3 10) : False:=by
  apply h.ban 0 [1,2,5,4,3,10,9,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v23,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v36,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v5)⟩
theorem c68736254016 (v6:p 0 7) (v24:p 2 6) (v36:p 3 10) : False:=by
  apply h.ban 0 [1,2,6,5,4,3,10,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v24,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v36,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v6)⟩
theorem c68753031296 (v7:p 0 8) (v25:p 2 7) (v36:p 3 10) : False:=by
  apply h.ban 0 [1,2,7,6,5,4,3,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v25,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v36,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v7)⟩
theorem c68786585600 (v26:p 2 8) (v36:p 3 10) : False:=by
  apply h.ban 0 [1,2,8,7,6,5,4,3,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v26,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v36,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
end A5.Pen.P12

import A5Packing
namespace A5.Pen.P11
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 11 p)
include h
theorem c2 (v1:p 0 2) : False:=by
  apply h.ban 0 [2,3,4,5,6,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v1,(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c256 (v8:p 0 9) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v8)⟩
theorem c2048 (v11:p 1 3) : False:=by
  apply h.ban 0 [1,3,4,5,6,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v11,(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c8196 (v2:p 0 3) (v13:p 1 5) : False:=by
  apply h.ban 0 [3,2,1,5,6,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v2,(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v13,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c16392 (v3:p 0 4) (v14:p 1 6) : False:=by
  apply h.ban 0 [4,3,2,1,6,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v14,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c32784 (v4:p 0 5) (v15:p 1 7) : False:=by
  apply h.ban 0 [5,4,3,2,1,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v4,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v15,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c65568 (v5:p 0 6) (v16:p 1 8) : False:=by
  apply h.ban 0 [6,5,4,3,2,1,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v16,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c131084 (v2:p 0 3) (v3:p 0 4) (v17:p 1 9) : False:=by
  apply h.ban 0 [3,2,1,9,8,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v2,(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v17,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c131136 (v6:p 0 7) (v17:p 1 9) : False:=by
  apply h.ban 0 [7,6,5,4,3,2,1,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v6,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v17,(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c196612 (v2:p 0 3) (v16:p 1 8) (v17:p 1 9) : False:=by
  apply h.ban 0 [3,4,5,6,7,8,1,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v2,(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v16),v17,(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c262144 (v18:p 1 10) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v18)⟩
theorem c1048576 (v20:p 2 4) : False:=by
  apply h.ban 0 [1,2,4,5,6,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v20,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c2097160 (v3:p 0 4) (v21:p 2 5) : False:=by
  apply h.ban 0 [4,3,2,5,6,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v21,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c4194320 (v4:p 0 5) (v22:p 2 6) : False:=by
  apply h.ban 0 [5,4,3,2,6,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v4,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v22,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c4198400 (v12:p 1 4) (v22:p 2 6) : False:=by
  apply h.ban 0 [1,4,3,2,6,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v12,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v22,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c4202504 (v3:p 0 4) (v13:p 1 5) (v22:p 2 6) : False:=by
  apply h.ban 0 [4,5,1,2,6,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.symm _ _ v13),(h.rim 1 (by decide)),v22,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c4227080 (v3:p 0 4) (v15:p 1 7) (v22:p 2 6) : False:=by
  apply h.ban 0 [4,5,6,2,1,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ v22),(h.symm _ _ (h.rim 1 (by decide))),v15,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c8388640 (v5:p 0 6) (v23:p 2 7) : False:=by
  apply h.ban 0 [6,5,4,3,2,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v23,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c8396800 (v13:p 1 5) (v23:p 2 7) : False:=by
  apply h.ban 0 [1,5,4,3,2,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v13,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v23,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c8519684 (v2:p 0 3) (v17:p 1 9) (v23:p 2 7) : False:=by
  apply h.ban 0 [3,4,5,6,7,2,1,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v2,(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.symm _ _ v23),(h.symm _ _ (h.rim 1 (by decide))),v17,(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c16777280 (v6:p 0 7) (v24:p 2 8) : False:=by
  apply h.ban 0 [7,6,5,4,3,2,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v6,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v24,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c16793600 (v14:p 1 6) (v24:p 2 8) : False:=by
  apply h.ban 0 [1,6,5,4,3,2,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v14,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v24,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c33554436 (v2:p 0 3) (v25:p 2 9) : False:=by
  apply h.ban 0 [1,2,9,8,7,6,5,4,3] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v25,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ v2)⟩
theorem c33554560 (v7:p 0 8) (v25:p 2 9) : False:=by
  apply h.ban 0 [8,7,6,5,4,3,2,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v7,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v25,(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c33562632 (v3:p 0 4) (v13:p 1 5) (v25:p 2 9) : False:=by
  apply h.ban 0 [1,5,6,7,8,9,2,3,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v13,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v25),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.symm _ _ v3)⟩
theorem c33587200 (v15:p 1 7) (v25:p 2 9) : False:=by
  apply h.ban 0 [1,7,6,5,4,3,2,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v25,(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c33619976 (v3:p 0 4) (v16:p 1 8) (v25:p 2 9) : False:=by
  apply h.ban 0 [4,5,6,7,8,1,2,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v16),(h.rim 1 (by decide)),v25,(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c50335744 (v12:p 1 4) (v24:p 2 8) (v25:p 2 9) : False:=by
  apply h.ban 0 [1,4,5,6,7,8,2,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v12,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v24),v25,(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c67108872 (v3:p 0 4) (v26:p 2 10) : False:=by
  apply h.ban 0 [1,2,10,9,8,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v26,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c67174400 (v16:p 1 8) (v26:p 2 10) : False:=by
  apply h.ban 0 [1,8,7,6,5,4,3,2,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v16,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v26,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c100667392 (v12:p 1 4) (v25:p 2 9) (v26:p 2 10) : False:=by
  apply h.ban 0 [1,4,5,6,7,8,9,2,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v12,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v25),v26,(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
theorem c268435456 (v28:p 3 5) : False:=by
  apply h.ban 0 [1,2,3,5,6,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v28,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 10 (by decide))))⟩
end A5.Pen.P11

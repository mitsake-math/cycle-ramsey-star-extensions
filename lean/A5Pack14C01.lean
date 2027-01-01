import A5Pack14C00
namespace A5.Pen.P14
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 14 p)
include h
theorem c2148007944 (v3:p 0 4) (v19:p 1 8) (v31:p 2 9) : False:=by
  apply h.ban 0 [4,5,6,7,8,1,2,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v19),(h.rim 1 (by decide)),v31,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c4294967552 (v8:p 0 9) (v32:p 2 10) : False:=by
  apply h.ban 0 [9,8,7,6,5,4,3,2,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v8,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v32,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c4295491584 (v19:p 1 8) (v32:p 2 10) : False:=by
  apply h.ban 0 [1,8,7,6,5,4,3,2,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v19,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v32,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c4296015880 (v3:p 0 4) (v20:p 1 9) (v32:p 2 10) : False:=by
  apply h.ban 0 [4,5,6,7,8,9,1,2,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v20),(h.rim 1 (by decide)),v32,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c4299161608 (v3:p 0 4) (v22:p 1 11) (v32:p 2 10) : False:=by
  apply h.ban 0 [4,5,6,7,8,9,10,2,1,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v32),(h.symm _ _ (h.rim 1 (by decide))),v22,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c4303355908 (v2:p 0 3) (v23:p 1 12) (v32:p 2 10) : False:=by
  apply h.ban 0 [3,4,5,6,7,8,9,10,2,1,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v2,(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v32),(h.symm _ _ (h.rim 1 (by decide))),v23,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c8589935104 (v9:p 0 10) (v33:p 2 11) : False:=by
  apply h.ban 0 [10,9,8,7,6,5,4,3,2,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v9,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v33,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c8590983168 (v20:p 1 9) (v33:p 2 11) : False:=by
  apply h.ban 0 [1,9,8,7,6,5,4,3,2,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v20,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v33,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c12884934656 (v15:p 1 4) (v32:p 2 10) (v33:p 2 11) : False:=by
  apply h.ban 0 [1,4,5,6,7,8,9,10,2,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v32),v33,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c17179869188 (v2:p 0 3) (v34:p 2 12) : False:=by
  apply h.ban 0 [1,2,12,11,10,9,8,7,6,5,4,3] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v34,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ v2)⟩
theorem c17179870208 (v10:p 0 11) (v34:p 2 12) : False:=by
  apply h.ban 0 [11,10,9,8,7,6,5,4,3,2,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v10,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v34,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c17181966336 (v21:p 1 10) (v34:p 2 12) : False:=by
  apply h.ban 0 [1,10,9,8,7,6,5,4,3,2,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v21,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v34,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c17184063496 (v3:p 0 4) (v22:p 1 11) (v34:p 2 12) : False:=by
  apply h.ban 0 [4,5,6,7,8,9,10,11,1,2,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v22),(h.rim 1 (by decide)),v34,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c34359738376 (v3:p 0 4) (v35:p 2 13) : False:=by
  apply h.ban 0 [1,2,13,12,11,10,9,8,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v35,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c34359738560 (v6:p 0 7) (v7:p 0 8) (v35:p 2 13) : False:=by
  apply h.ban 0 [7,6,5,4,3,2,13,12,11,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v6,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v35,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v7)⟩
theorem c34359836672 (v15:p 1 4) (v16:p 1 5) (v35:p 2 13) : False:=by
  apply h.ban 1 [4,3,2,13,12,11,10,9,8,7,6,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v15,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v35,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v16)⟩
theorem c34359869568 (v7:p 0 8) (v17:p 1 6) (v35:p 2 13) : False:=by
  apply h.ban 0 [1,6,5,4,3,2,13,12,11,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v17,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v35,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v7)⟩
theorem c34360524800 (v18:p 1 7) (v19:p 1 8) (v35:p 2 13) : False:=by
  apply h.ban 1 [7,6,5,4,3,2,13,12,11,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v18,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v35,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v19)⟩
theorem c34363932672 (v22:p 1 11) (v35:p 2 13) : False:=by
  apply h.ban 0 [1,11,10,9,8,7,6,5,4,3,2,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v22,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v35,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c51539640320 (v15:p 1 4) (v34:p 2 12) (v35:p 2 13) : False:=by
  apply h.ban 0 [1,4,5,6,7,8,9,10,11,12,2,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v34),v35,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c137438953472 (v37:p 3 5) : False:=by
  apply h.ban 0 [1,2,3,5,6,7,8,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v37,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c274877972480 (v16:p 1 5) (v38:p 3 6) : False:=by
  apply h.ban 0 [1,5,4,3,6,7,8,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v16,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v38,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c274878431240 (v3:p 0 4) (v19:p 1 8) (v38:p 3 6) : False:=by
  apply h.ban 0 [4,5,6,3,2,1,8,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ v38),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v19,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c292057776144 (v4:p 0 5) (v34:p 2 12) (v38:p 3 6) : False:=by
  apply h.ban 0 [1,2,12,11,10,9,8,7,6,3,4,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v34,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v38),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.symm _ _ v4)⟩
theorem c549755879432 (v3:p 0 4) (v16:p 1 5) (v39:p 3 7) : False:=by
  apply h.ban 0 [4,5,1,2,3,7,8,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.symm _ _ v16),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v39,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c549755944960 (v17:p 1 6) (v39:p 3 7) : False:=by
  apply h.ban 0 [1,6,5,4,3,7,8,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v17,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v39,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c549756862472 (v3:p 0 4) (v20:p 1 9) (v39:p 3 7) : False:=by
  apply h.ban 0 [4,5,6,7,3,2,1,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.symm _ _ v39),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v20,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c549890031616 (v27:p 2 5) (v39:p 3 7) : False:=by
  apply h.ban 0 [1,2,5,4,3,7,8,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v27,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v39,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c550024249352 (v3:p 0 4) (v28:p 2 6) (v39:p 3 7) : False:=by
  apply h.ban 0 [4,5,6,2,3,7,8,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ v28),(h.rim 2 (by decide)),v39,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c550829555720 (v3:p 0 4) (v30:p 2 8) (v39:p 3 7) : False:=by
  apply h.ban 0 [4,5,6,7,3,2,8,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.symm _ _ v39),(h.symm _ _ (h.rim 2 (by decide))),v30,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c584115552272 (v4:p 0 5) (v35:p 2 13) (v39:p 3 7) : False:=by
  apply h.ban 0 [1,2,13,12,11,10,9,8,7,3,4,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v35,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v39),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.symm _ _ v4)⟩
theorem c824633753600 (v15:p 1 4) (v38:p 3 6) (v39:p 3 7) : False:=by
  apply h.ban 0 [1,4,5,6,3,7,8,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ v38),v39,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
end A5.Pen.P14

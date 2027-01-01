import A5Packing
namespace A5.Pen.P10
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 10 p)
include h
theorem c2 (v1:p 0 2) : False:=by
  apply h.ban 0 [2,3,4,5,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v1,(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c128 (v7:p 0 8) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v7)⟩
theorem c1024 (v10:p 1 3) : False:=by
  apply h.ban 0 [1,3,4,5,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v10,(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c4100 (v2:p 0 3) (v12:p 1 5) : False:=by
  apply h.ban 0 [3,2,1,5,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v2,(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v12,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c8200 (v3:p 0 4) (v13:p 1 6) : False:=by
  apply h.ban 0 [4,3,2,1,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v13,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c16400 (v4:p 0 5) (v14:p 1 7) : False:=by
  apply h.ban 0 [5,4,3,2,1,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v4,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v14,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c32800 (v5:p 0 6) (v15:p 1 8) : False:=by
  apply h.ban 0 [6,5,4,3,2,1,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v15,(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c49156 (v2:p 0 3) (v14:p 1 7) (v15:p 1 8) : False:=by
  apply h.ban 0 [3,4,5,6,7,1,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v2,(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.symm _ _ v14),v15,(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c65536 (v16:p 1 9) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v16)⟩
theorem c262144 (v18:p 2 4) : False:=by
  apply h.ban 0 [1,2,4,5,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v18,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c524296 (v3:p 0 4) (v19:p 2 5) : False:=by
  apply h.ban 0 [4,3,2,5,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v19,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c1048592 (v4:p 0 5) (v20:p 2 6) : False:=by
  apply h.ban 0 [5,4,3,2,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v4,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v20,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c1050624 (v11:p 1 4) (v20:p 2 6) : False:=by
  apply h.ban 0 [1,4,3,2,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v11,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v20,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c1052680 (v3:p 0 4) (v12:p 1 5) (v20:p 2 6) : False:=by
  apply h.ban 0 [4,5,1,2,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.symm _ _ v12),(h.rim 1 (by decide)),v20,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c1064968 (v3:p 0 4) (v14:p 1 7) (v20:p 2 6) : False:=by
  apply h.ban 0 [4,5,6,2,1,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ v20),(h.symm _ _ (h.rim 1 (by decide))),v14,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c2097184 (v5:p 0 6) (v21:p 2 7) : False:=by
  apply h.ban 0 [6,5,4,3,2,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v21,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c2101248 (v12:p 1 5) (v21:p 2 7) : False:=by
  apply h.ban 0 [1,5,4,3,2,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v12,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v21,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c4194308 (v2:p 0 3) (v22:p 2 8) : False:=by
  apply h.ban 0 [1,2,8,7,6,5,4,3] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v22,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ v2)⟩
theorem c4194368 (v6:p 0 7) (v22:p 2 8) : False:=by
  apply h.ban 0 [7,6,5,4,3,2,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v6,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v22,(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c4202496 (v13:p 1 6) (v22:p 2 8) : False:=by
  apply h.ban 0 [1,6,5,4,3,2,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v13,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v22,(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c8388616 (v3:p 0 4) (v23:p 2 9) : False:=by
  apply h.ban 0 [1,2,9,8,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v23,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c8394752 (v11:p 1 4) (v12:p 1 5) (v23:p 2 9) : False:=by
  apply h.ban 1 [4,3,2,9,8,7,6,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v11,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v23,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v12)⟩
theorem c8404992 (v14:p 1 7) (v23:p 2 9) : False:=by
  apply h.ban 0 [1,7,6,5,4,3,2,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v14,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v23,(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c33554432 (v25:p 3 5) : False:=by
  apply h.ban 0 [1,2,3,5,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v25,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c67112960 (v12:p 1 5) (v26:p 3 6) : False:=by
  apply h.ban 0 [1,5,4,3,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v12,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v26,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c134225920 (v13:p 1 6) (v27:p 3 7) : False:=by
  apply h.ban 0 [1,6,5,4,3,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v13,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v27,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c134742016 (v19:p 2 5) (v27:p 3 7) : False:=by
  apply h.ban 0 [1,2,5,4,3,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v19,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v27,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c135266312 (v3:p 0 4) (v20:p 2 6) (v27:p 3 7) : False:=by
  apply h.ban 0 [4,5,6,2,3,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ v20),(h.rim 2 (by decide)),v27,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c142606352 (v4:p 0 5) (v23:p 2 9) (v27:p 3 7) : False:=by
  apply h.ban 0 [1,2,9,8,7,3,4,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v23,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v27),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.symm _ _ v4)⟩
theorem c201328640 (v11:p 1 4) (v26:p 3 6) (v27:p 3 7) : False:=by
  apply h.ban 0 [1,4,5,6,3,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v11,(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ v26),v27,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
theorem c268435464 (v3:p 0 4) (v28:p 3 8) : False:=by
  apply h.ban 0 [1,2,3,8,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v28,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c268451840 (v14:p 1 7) (v28:p 3 8) : False:=by
  apply h.ban 0 [1,7,6,5,4,3,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v14,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v28,(h.rim 8 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 9 (by decide))))⟩
end A5.Pen.P10

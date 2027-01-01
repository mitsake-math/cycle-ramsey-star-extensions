import A5Pack9C00
namespace A5.Pen.P9
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 9 p)
include h
theorem c268566532 (v2:p 0 3) (v17:p 2 5) (v28:p 4 7) : False:=by
  apply h.ban 0 [1,2,5,6,7,4,3] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v17,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.symm _ _ v28),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ v2)⟩
theorem c268697600 (v18:p 2 6) (v28:p 4 7) : False:=by
  apply h.ban 0 [1,2,6,5,4,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v18,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v28,(h.rim 7 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 8 (by decide))))⟩
theorem c285212704 (v5:p 0 6) (v24:p 3 7) (v28:p 4 7) : False:=by
  apply h.ban 0 [1,2,3,7,4,5,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v24,(h.symm _ _ v28),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.symm _ _ v5)⟩
theorem c536870944 (v5:p 0 6) (v29:p 4 8) : False:=by
  apply h.ban 0 [1,2,3,4,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v29,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v5)⟩
theorem c536872960 (v11:p 1 5) (v29:p 4 8) : False:=by
  apply h.ban 1 [2,3,4,8,7,6,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v29,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v11)⟩
theorem c537141248 (v13:p 1 7) (v18:p 2 6) (v29:p 4 8) : False:=by
  apply h.ban 0 [1,7,6,2,3,4,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v13,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v18),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v29,(h.symm _ _ (h.symm _ _ (h.rim 8 (by decide))))⟩
theorem c537395200 (v19:p 2 7) (v29:p 4 8) : False:=by
  apply h.ban 0 [1,2,7,6,5,4,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v19,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v29,(h.symm _ _ (h.symm _ _ (h.rim 8 (by decide))))⟩
theorem c545259520 (v23:p 3 6) (v29:p 4 8) : False:=by
  apply h.ban 0 [1,2,3,6,5,4,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v23,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v29,(h.symm _ _ (h.symm _ _ (h.rim 8 (by decide))))⟩
theorem c805437440 (v17:p 2 5) (v28:p 4 7) (v29:p 4 8) : False:=by
  apply h.ban 0 [1,2,5,6,7,4,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v17,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.symm _ _ v28),v29,(h.symm _ _ (h.symm _ _ (h.rim 8 (by decide))))⟩
theorem c2147483648 (v31:p 5 7) : False:=by
  apply h.ban 0 [1,2,3,4,5,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v31,(h.rim 7 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 8 (by decide))))⟩
theorem c4294971392 (v12:p 1 6) (v32:p 5 8) : False:=by
  apply h.ban 1 [2,3,4,5,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v32,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v12)⟩
theorem c4294975492 (v2:p 0 3) (v13:p 1 7) (v32:p 5 8) : False:=by
  apply h.ban 0 [3,2,1,7,6,5,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v2,(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v13,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v32,(h.symm _ _ (h.symm _ _ (h.rim 8 (by decide))))⟩
theorem c4295229448 (v3:p 0 4) (v18:p 2 6) (v32:p 5 8) : False:=by
  apply h.ban 0 [1,2,6,7,8,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v18,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v32),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c4303355920 (v4:p 0 5) (v23:p 3 6) (v32:p 5 8) : False:=by
  apply h.ban 0 [1,2,3,6,7,8,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v23,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v32),(h.symm _ _ v4)⟩
theorem c4303618048 (v18:p 2 6) (v23:p 3 6) (v32:p 5 8) : False:=by
  apply h.ban 0 [1,2,6,3,4,5,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v18,(h.symm _ _ v23),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v32,(h.symm _ _ (h.symm _ _ (h.rim 8 (by decide))))⟩
theorem c4311744512 (v24:p 3 7) (v32:p 5 8) : False:=by
  apply h.ban 0 [1,2,3,7,6,5,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v24,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v32,(h.symm _ _ (h.symm _ _ (h.rim 8 (by decide))))⟩
theorem c4831846400 (v13:p 1 7) (v29:p 4 8) (v32:p 5 8) : False:=by
  apply h.ban 1 [2,3,4,8,5,6,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v29,(h.symm _ _ v32),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.symm _ _ v13)⟩
theorem c17179869184 (v34:p 6 8) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v34,(h.symm _ _ (h.symm _ _ (h.rim 8 (by decide))))⟩
end A5.Pen.P9

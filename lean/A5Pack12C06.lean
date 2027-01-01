import A5Pack12C05
namespace A5.Pen.P12
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 12 p)
include h
theorem c576460752437641220 (v2:p 0 3) (v27:p 2 9) (v59:p 7 11) : False:=by
  apply h.ban 0 [1,2,9,10,11,7,6,5,4,3] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v27,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v59),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ v2)⟩
theorem c576460752571858976 (v5:p 0 6) (v28:p 2 10) (v59:p 7 11) : False:=by
  apply h.ban 0 [6,5,4,3,2,10,9,8,7,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v28,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v59,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c576460769483300864 (v13:p 1 4) (v34:p 3 8) (v59:p 7 11) : False:=by
  apply h.ban 1 [2,3,8,9,10,11,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),v34,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v59),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v13)⟩
theorem c576460821031288832 (v23:p 2 5) (v36:p 3 10) (v59:p 7 11) : False:=by
  apply h.ban 0 [1,2,5,4,3,10,9,8,7,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v23,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v36,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v59,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c576465154644901888 (v32:p 3 6) (v42:p 4 9) (v59:p 7 11) : False:=by
  apply h.ban 0 [1,2,3,6,5,4,9,8,7,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v32,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v42,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v59,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c576601489791778880 (v6:p 0 7) (v47:p 5 8) (v59:p 7 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,8,9,10,11,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v47,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v59),(h.symm _ _ v6)⟩
theorem c577023702256844800 (v49:p 5 10) (v59:p 7 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,10,9,8,7,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v49,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v59,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c585467951558164480 (v53:p 6 9) (v59:p 7 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,9,8,7,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v53,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v59,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c594475150812905600 (v7:p 0 8) (v54:p 6 10) (v59:p 7 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,10,11,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v54,(h.rim 10 (by decide)),(h.symm _ _ v59),(h.rim 7 (by decide)),(h.symm _ _ v7)⟩
theorem c612489549322911744 (v19:p 1 10) (v55:p 6 11) (v59:p 7 11) : False:=by
  apply h.ban 1 [2,3,4,5,6,11,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v55,(h.symm _ _ v59),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v19)⟩
theorem c2305843009213693952 (v61:p 8 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v61,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c4611686018427650048 (v18:p 1 9) (v62:p 8 11) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,8,11,10,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v62,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v18)⟩
theorem c4611686018427912224 (v5:p 0 6) (v19:p 1 10) (v62:p 8 11) : False:=by
  apply h.ban 0 [6,5,4,3,2,1,10,9,8,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v19,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v62,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c4611686018695823424 (v6:p 0 7) (v28:p 2 10) (v62:p 8 11) : False:=by
  apply h.ban 0 [7,6,5,4,3,2,10,9,8,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v6,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v28,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v62,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c4611686052787650560 (v19:p 1 10) (v35:p 3 9) (v62:p 8 11) : False:=by
  apply h.ban 0 [1,10,9,3,4,5,6,7,8,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v19,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v35),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v62,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c4611694814553964544 (v25:p 2 7) (v43:p 4 10) (v62:p 8 11) : False:=by
  apply h.ban 0 [1,2,7,6,5,4,10,9,8,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v25,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v43,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v62,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c4611694818815377408 (v32:p 3 6) (v43:p 4 10) (v62:p 8 11) : False:=by
  apply h.ban 0 [1,2,3,6,5,4,10,9,8,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v32,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v43,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v62,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c4612248976970743808 (v33:p 3 7) (v49:p 5 10) (v62:p 8 11) : False:=by
  apply h.ban 0 [1,2,3,7,6,5,10,9,8,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v33,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v49,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v62,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c4620974692658839552 (v48:p 5 9) (v53:p 6 9) (v62:p 8 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,9,6,7,8,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v48,(h.symm _ _ v53),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v62,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c4629700416936869888 (v54:p 6 10) (v62:p 8 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,10,9,8,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v54,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v62,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c18446744073709551616 (v64:p 9 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,9,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v64,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
end A5.Pen.P12

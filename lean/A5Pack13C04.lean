import A5Pack13C03
namespace A5.Pen.P13
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 13 p)
include h
theorem c18084767320768512 (v26:p 2 6) (v46:p 4 9) (v54:p 5 10) : False:=by
  apply h.ban 0 [1,2,6,7,8,9,4,5,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v26,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v46),(h.rim 4 (by decide)),v54,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c36028797018964000 (v5:p 0 6) (v55:p 5 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,11,10,9,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v55,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v5)⟩
theorem c36028797019095552 (v9:p 0 10) (v17:p 1 7) (v55:p 5 11) : False:=by
  apply h.ban 0 [10,9,8,7,1,2,3,4,5,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v9,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v17),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v55,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c36028797154230272 (v20:p 1 10) (v27:p 2 7) (v55:p 5 11) : False:=by
  apply h.ban 0 [1,10,9,8,7,2,3,4,5,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v20,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v27),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v55,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c36028797555851264 (v14:p 1 4) (v29:p 2 9) (v55:p 5 11) : False:=by
  apply h.ban 0 [1,4,3,2,9,8,7,6,5,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v14,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v29,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v55,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c36028831379750912 (v20:p 1 10) (v35:p 3 6) (v55:p 5 11) : False:=by
  apply h.ban 0 [1,10,9,8,7,6,3,4,5,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v20,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v35),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v55,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c36028866812182528 (v30:p 2 10) (v36:p 3 7) (v55:p 5 11) : False:=by
  apply h.ban 0 [1,2,10,9,8,7,3,4,5,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v30,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v36),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v55,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c36029346774777856 (v39:p 3 10) (v55:p 5 11) : False:=by
  apply h.ban 0 [1,2,3,10,9,8,7,6,5,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v39,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v55,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c36099165763141632 (v46:p 4 9) (v55:p 5 11) : False:=by
  apply h.ban 0 [1,2,3,4,9,8,7,6,5,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v46,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v55,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c36169603226796032 (v36:p 3 7) (v47:p 4 10) (v55:p 5 11) : False:=by
  apply h.ban 0 [1,2,3,7,8,9,10,4,5,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v36,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v47),(h.rim 4 (by decide)),v55,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c72057594037928000 (v6:p 0 7) (v56:p 5 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,12,11,10,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v56,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v6)⟩
theorem c72057594037993472 (v16:p 1 6) (v56:p 5 12) : False:=by
  apply h.ban 1 [2,3,4,5,12,11,10,9,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v56,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v16)⟩
theorem c72057594038976520 (v3:p 0 4) (v20:p 1 10) (v56:p 5 12) : False:=by
  apply h.ban 0 [4,3,2,1,10,9,8,7,6,5,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v20,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v56,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c72057594040025092 (v2:p 0 3) (v21:p 1 11) (v56:p 5 12) : False:=by
  apply h.ban 0 [3,2,1,11,10,9,8,7,6,5,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v2,(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v21,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v56,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c72057595111686144 (v14:p 1 4) (v30:p 2 10) (v56:p 5 12) : False:=by
  apply h.ban 0 [1,4,3,2,10,9,8,7,6,5,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v14,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v30,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v56,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c72057662757404680 (v3:p 0 4) (v36:p 3 7) (v56:p 5 12) : False:=by
  apply h.ban 0 [1,2,3,7,8,9,10,11,12,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v36,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v56),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c72057868915835392 (v9:p 0 10) (v38:p 3 9) (v56:p 5 12) : False:=by
  apply h.ban 0 [1,2,3,9,8,7,6,5,12,11,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v38,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v56,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v9)⟩
theorem c72058143793742080 (v8:p 0 9) (v39:p 3 10) (v56:p 5 12) : False:=by
  apply h.ban 0 [1,2,3,10,11,12,5,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v39,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v56),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v8)⟩
theorem c72058693549555712 (v40:p 3 11) (v56:p 5 12) : False:=by
  apply h.ban 0 [1,2,3,11,10,9,8,7,6,5,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v40,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v56,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c72075186223972368 (v4:p 0 5) (v44:p 4 7) (v56:p 5 12) : False:=by
  apply h.ban 0 [1,2,3,4,7,8,9,10,11,12,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v44,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v56),(h.symm _ _ v4)⟩
theorem c72092778410016800 (v5:p 0 6) (v45:p 4 8) (v56:p 5 12) : False:=by
  apply h.ban 0 [1,2,3,4,8,9,10,11,12,5,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v45,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v56),(h.rim 5 (by decide)),(h.symm _ _ v5)⟩
theorem c72127962783154176 (v20:p 1 10) (v46:p 4 9) (v56:p 5 12) : False:=by
  apply h.ban 1 [2,3,4,9,8,7,6,5,12,11,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v46,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v56,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v20)⟩
theorem c72198331526283264 (v47:p 4 10) (v56:p 5 12) : False:=by
  apply h.ban 0 [1,2,3,4,10,9,8,7,6,5,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v47,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v56,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c72620543991349760 (v9:p 0 10) (v49:p 4 12) (v56:p 5 12) : False:=by
  apply h.ban 0 [1,2,3,4,12,5,6,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v49,(h.symm _ _ v56),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v9)⟩
theorem c288230376151711744 (v58:p 6 8) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,8,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v58,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c576460890010812416 (v28:p 2 8) (v37:p 3 8) (v59:p 6 9) : False:=by
  apply h.ban 0 [1,2,8,3,4,5,6,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v28,(h.symm _ _ v37),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v59,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c576478413208944640 (v36:p 3 7) (v44:p 4 7) (v59:p 6 9) : False:=by
  apply h.ban 0 [1,2,3,7,4,5,6,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v36,(h.symm _ _ v44),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v59,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c576495936675512320 (v45:p 4 8) (v59:p 6 9) : False:=by
  apply h.ban 0 [1,2,3,4,8,7,6,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v45,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v59,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c576601489925996544 (v27:p 2 7) (v47:p 4 10) (v59:p 6 9) : False:=by
  apply h.ban 0 [1,2,7,8,9,6,5,4,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v27,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v59),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v47,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c576742295999610880 (v36:p 3 7) (v48:p 4 11) (v59:p 6 9) : False:=by
  apply h.ban 0 [1,2,3,7,8,9,6,5,4,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v36,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v59),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v48,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c612489549322387584 (v7:p 0 8) (v55:p 5 11) (v59:p 6 9) : False:=by
  apply h.ban 0 [1,2,3,4,5,11,10,9,6,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v55,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v59),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v7)⟩
theorem c1152921504607109376 (v8:p 0 9) (v18:p 1 8) (v60:p 6 10) : False:=by
  apply h.ban 0 [9,8,1,2,3,4,5,6,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v8,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v18),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v60,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
end A5.Pen.P13

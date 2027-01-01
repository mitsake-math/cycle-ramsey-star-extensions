import A5Pack13C04
namespace A5.Pen.P13
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 13 p)
include h
theorem c1152921504741064960 (v8:p 0 9) (v27:p 2 7) (v60:p 6 10) : False:=by
  apply h.ban 0 [9,8,7,2,3,4,5,6,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v8,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v27),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v60,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c1152921508901945344 (v17:p 1 7) (v32:p 2 12) (v60:p 6 10) : False:=by
  apply h.ban 0 [1,7,8,9,10,6,5,4,3,2,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v17,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v60),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v32,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c1152991873351024640 (v46:p 4 9) (v60:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,9,8,7,6,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v46,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v60,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c1153484454560268544 (v8:p 0 9) (v49:p 4 12) (v60:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,12,11,10,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v49,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v60),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v8)⟩
theorem c1157425104234217472 (v52:p 5 8) (v60:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,8,7,6,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v52,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v60,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c1188950301625811200 (v8:p 0 9) (v55:p 5 11) (v60:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,11,10,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v55,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v60),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v8)⟩
theorem c1224996690830819328 (v44:p 4 7) (v56:p 5 12) (v60:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,7,8,9,10,6,5,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v44,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v60),(h.symm _ _ (h.rim 5 (by decide))),v56,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c1729399849096314880 (v44:p 4 7) (v59:p 6 9) (v60:p 6 10) : False:=by
  apply h.ban 0 [1,2,3,4,7,8,9,6,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v44,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v59),v60,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c2305843009213694016 (v6:p 0 7) (v61:p 6 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,11,10,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v61,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v6)⟩
theorem c2305843009214742536 (v3:p 0 4) (v20:p 1 10) (v61:p 6 11) : False:=by
  apply h.ban 0 [4,3,2,1,10,9,8,7,6,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v20,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v61,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c2305843009348435968 (v19:p 1 9) (v27:p 2 7) (v61:p 6 11) : False:=by
  apply h.ban 0 [1,9,8,7,2,3,4,5,6,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v19,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v27),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v61,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c2305843009750597632 (v15:p 1 5) (v29:p 2 9) (v61:p 6 11) : False:=by
  apply h.ban 0 [1,5,4,3,2,9,8,7,6,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v29,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v61,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c2305843077933170696 (v3:p 0 4) (v36:p 3 7) (v61:p 6 11) : False:=by
  apply h.ban 0 [1,2,3,7,8,9,10,11,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v36,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v61),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c2305983746702049280 (v47:p 4 10) (v61:p 6 11) : False:=by
  apply h.ban 0 [1,2,3,4,10,9,8,7,6,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v47,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v61,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c2310346608841064704 (v8:p 0 9) (v52:p 5 8) (v61:p 6 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,8,7,6,11,10,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v52,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v61,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v8)⟩
theorem c2314850208468434944 (v53:p 5 9) (v61:p 6 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,9,8,7,6,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v53,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v61,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c2341871806232658432 (v9:p 0 10) (v55:p 5 11) (v61:p 6 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,11,6,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v55,(h.symm _ _ v61),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v9)⟩
theorem c4611686018427388032 (v7:p 0 8) (v62:p 6 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,12,11,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v62,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v7)⟩
theorem c4611686018427518976 (v17:p 1 7) (v62:p 6 12) : False:=by
  apply h.ban 1 [2,3,4,5,6,12,11,10,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v62,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v17)⟩
theorem c4611686018562654208 (v20:p 1 10) (v27:p 2 7) (v62:p 6 12) : False:=by
  apply h.ban 0 [1,10,9,8,7,2,3,4,5,6,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v20,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v27),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v62,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c4611686018697920512 (v21:p 1 11) (v28:p 2 8) (v62:p 6 12) : False:=by
  apply h.ban 0 [1,11,10,9,8,2,3,4,5,6,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v21,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v28),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v62,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c4611686087146881024 (v14:p 1 4) (v36:p 3 7) (v62:p 6 12) : False:=by
  apply h.ban 1 [2,3,7,8,9,10,11,12,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),v36,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v62),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v14)⟩
theorem c4611703612760915968 (v31:p 2 11) (v44:p 4 7) (v62:p 6 12) : False:=by
  apply h.ban 0 [1,2,11,10,9,8,7,4,5,6,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v31,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v44),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v62,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c4611967493404098560 (v48:p 4 11) (v62:p 6 12) : False:=by
  apply h.ban 0 [1,2,3,4,11,10,9,8,7,6,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v48,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v62,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c4616189618055282688 (v19:p 1 9) (v52:p 5 8) (v62:p 6 12) : False:=by
  apply h.ban 1 [2,3,4,5,8,7,6,12,11,10,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v52,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v62,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v19)⟩
theorem c4629700416936869888 (v54:p 5 10) (v62:p 6 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,10,9,8,7,6,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v54,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v62,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c18446744073709551616 (v64:p 7 9) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v64,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c36893488147955974176 (v5:p 0 6) (v29:p 2 9) (v65:p 7 10) : False:=by
  apply h.ban 0 [6,5,4,3,2,9,8,7,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v29,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v65,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c36893488147956006912 (v15:p 1 5) (v29:p 2 9) (v65:p 7 10) : False:=by
  apply h.ban 0 [1,5,4,3,2,9,8,7,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v29,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v65,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c36893558791041187840 (v38:p 3 9) (v46:p 4 9) (v65:p 7 10) : False:=by
  apply h.ban 0 [1,2,3,9,4,5,6,7,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v38,(h.symm _ _ v46),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v65,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c36898026931418562560 (v45:p 4 8) (v52:p 5 8) (v65:p 7 10) : False:=by
  apply h.ban 0 [1,2,3,4,8,5,6,7,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v45,(h.symm _ _ v52),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v65,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c36902495346673844224 (v53:p 5 9) (v65:p 7 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,9,8,7,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v53,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v65,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
end A5.Pen.P13

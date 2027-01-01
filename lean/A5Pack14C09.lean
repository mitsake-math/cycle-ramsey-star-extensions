import A5Pack14C08
namespace A5.Pen.P14
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 14 p)
include h
theorem c4722375491168411582464 (v40:p 3 8) (v53:p 4 12) (v72:p 7 10) : False:=by
  apply h.ban 0 [1,2,3,8,9,10,7,6,5,4,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v40,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v72),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v53,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c4722654713245796925440 (v58:p 5 9) (v72:p 7 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,9,8,7,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v58,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v72,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c4723519405473763688448 (v40:p 3 8) (v60:p 5 11) (v72:p 7 10) : False:=by
  apply h.ban 0 [1,2,3,8,9,10,7,6,5,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v40,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v72),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v60,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c4724672888828812328960 (v49:p 4 8) (v61:p 5 12) (v72:p 7 10) : False:=by
  apply h.ban 0 [1,2,3,4,8,9,10,7,6,5,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v49,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v72),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v61,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c4726978168888072601856 (v8:p 0 9) (v62:p 5 13) (v72:p 7 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,13,12,11,10,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v62,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v72),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v8)⟩
theorem c5312662293228351913984 (v20:p 1 9) (v69:p 6 13) (v72:p 7 10) : False:=by
  apply h.ban 1 [2,3,4,5,6,13,12,11,10,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v69,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v72),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v20)⟩
theorem c9444732965739291476480 (v9:p 0 10) (v20:p 1 9) (v73:p 7 11) : False:=by
  apply h.ban 0 [10,9,1,2,3,4,5,6,7,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v9,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v20),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v73,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9444732965739298816256 (v8:p 0 9) (v23:p 1 12) (v73:p 7 11) : False:=by
  apply h.ban 0 [9,10,11,7,6,5,4,3,2,1,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v8,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v73),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v23,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9444732965740364169728 (v9:p 0 10) (v30:p 2 8) (v73:p 7 11) : False:=by
  apply h.ban 0 [10,9,8,2,3,4,5,6,7,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v9,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v30),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v73,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9444732965773650690048 (v19:p 1 8) (v35:p 2 13) (v73:p 7 11) : False:=by
  apply h.ban 0 [1,8,9,10,11,7,6,5,4,3,2,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v19,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v73),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v35,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9444732966840949538816 (v31:p 2 9) (v40:p 3 8) (v73:p 7 11) : False:=by
  apply h.ban 0 [1,2,9,8,3,4,5,6,7,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v31,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v40),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v73,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9444732970137471156224 (v27:p 2 5) (v42:p 3 10) (v73:p 7 11) : False:=by
  apply h.ban 0 [1,2,5,4,3,10,9,8,7,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v27,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v42,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v73,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9444734091914075176960 (v38:p 3 6) (v50:p 4 9) (v73:p 7 11) : False:=by
  apply h.ban 0 [1,2,3,6,5,4,9,8,7,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v38,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v50,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v73,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9445309426491593850880 (v59:p 5 10) (v73:p 7 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,10,9,8,7,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v59,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v73,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9449344651757717815808 (v9:p 0 10) (v62:p 5 13) (v73:p 7 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,13,12,11,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v62,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ v73),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v9)⟩
theorem c9481626453886709530624 (v65:p 6 9) (v73:p 7 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,9,8,7,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v65,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v73,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9518520504984082055168 (v49:p 4 8) (v66:p 6 10) (v73:p 7 11) : False:=by
  apply h.ban 0 [1,2,3,4,8,9,10,6,7,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v49,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v66),(h.rim 6 (by decide)),v73,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9739880870918643253760 (v9:p 0 10) (v68:p 6 12) (v73:p 7 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,12,11,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v68,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ v73),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v9)⟩
theorem c10035028776097998176256 (v21:p 1 10) (v69:p 6 13) (v73:p 7 11) : False:=by
  apply h.ban 1 [2,3,4,5,6,13,12,11,7,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v69,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ v73),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v21)⟩
theorem c14167243563797011496960 (v57:p 5 8) (v72:p 7 10) (v73:p 7 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,8,9,10,7,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v57,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v72),v73,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c18889465931478580854912 (v7:p 0 8) (v74:p 7 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,12,11,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v74,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v7)⟩
theorem c18889465931480732532736 (v22:p 1 11) (v31:p 2 9) (v74:p 7 12) : False:=by
  apply h.ban 0 [1,11,10,9,2,3,4,5,6,7,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v22,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v31),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v74,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c18889465931512941641728 (v20:p 1 9) (v35:p 2 13) (v74:p 7 12) : False:=by
  apply h.ban 0 [1,9,10,11,12,7,6,5,4,3,2,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v20,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v74),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v35,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c18889465932578092482568 (v3:p 0 4) (v40:p 3 8) (v74:p 7 12) : False:=by
  apply h.ban 0 [1,2,3,8,9,10,11,12,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v40,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v74),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c18889465933686194044928 (v33:p 2 11) (v41:p 3 9) (v74:p 7 12) : False:=by
  apply h.ban 0 [1,2,11,10,9,3,4,5,6,7,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v33,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v41),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v74,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c18889466494437124210688 (v33:p 2 11) (v49:p 4 8) (v74:p 7 12) : False:=by
  apply h.ban 0 [1,2,11,10,9,8,4,5,6,7,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v33,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v49),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v74,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c18889483945878164078592 (v30:p 2 8) (v54:p 4 13) (v74:p 7 12) : False:=by
  apply h.ban 0 [1,2,8,9,10,11,12,7,6,5,4,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v30,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v74),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v54,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c18889610055462749732864 (v43:p 3 11) (v57:p 5 8) (v74:p 7 12) : False:=by
  apply h.ban 0 [1,2,3,11,10,9,8,5,6,7,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v43,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v57),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v74,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c18890618852983187701760 (v60:p 5 11) (v74:p 7 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,11,10,9,8,7,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v60,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v74,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c18894077618596519870464 (v40:p 3 8) (v62:p 5 13) (v74:p 7 12) : False:=by
  apply h.ban 0 [1,2,3,8,9,10,11,12,7,6,5,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v40,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v74),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v62,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c18926359419625999958528 (v9:p 0 10) (v65:p 6 9) (v74:p 7 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,9,8,7,12,11,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v65,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v74,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v9)⟩
theorem c18963252907773419061248 (v66:p 6 10) (v74:p 7 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,10,9,8,7,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v66,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v74,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
end A5.Pen.P14

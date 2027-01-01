import A5Pack14C09
namespace A5.Pen.P14
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 14 p)
include h
theorem c37778931862957161709824 (v8:p 0 9) (v75:p 7 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,13,12,11,10,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v75,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v8)⟩
theorem c37778931862957162233856 (v19:p 1 8) (v75:p 7 13) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,13,12,11,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v75,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v19)⟩
theorem c37778931862965751775232 (v17:p 1 6) (v33:p 2 11) (v75:p 7 13) : False:=by
  apply h.ban 0 [1,6,5,4,3,2,11,10,9,8,7,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v17,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v33,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v75,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c37778931864056673337360 (v4:p 0 5) (v40:p 3 8) (v75:p 7 13) : False:=by
  apply h.ban 0 [1,2,3,8,9,10,11,12,13,7,6,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v40,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ v75),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v4)⟩
theorem c37778931880549481971712 (v27:p 2 5) (v44:p 3 12) (v75:p 7 13) : False:=by
  apply h.ban 0 [1,2,5,4,3,12,11,10,9,8,7,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v27,(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v44,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v75,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c37778932425907115130912 (v5:p 0 6) (v49:p 4 8) (v75:p 7 13) : False:=by
  apply h.ban 0 [1,2,3,4,8,9,10,11,12,13,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v49,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ v75),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v5)⟩
theorem c37778936366831666987008 (v38:p 3 6) (v52:p 4 11) (v75:p 7 13) : False:=by
  apply h.ban 0 [1,2,3,6,5,4,11,10,9,8,7,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v38,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v52,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v75,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c37779220093333313421440 (v7:p 0 8) (v58:p 5 9) (v75:p 7 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,9,10,11,12,13,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v58,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ v75),(h.rim 7 (by decide)),(h.symm _ _ v7)⟩
theorem c37781237705966375403520 (v61:p 5 12) (v75:p 7 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,12,11,10,9,8,7,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v61,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v75,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c37815825351104582909952 (v21:p 1 10) (v65:p 6 9) (v75:p 7 13) : False:=by
  apply h.ban 1 [2,3,4,5,6,9,8,7,13,12,11,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v65,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v75,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v21)⟩
theorem c37852718839251999916160 (v7:p 0 8) (v66:p 6 10) (v75:p 7 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,10,11,12,13,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v66,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ v75),(h.rim 7 (by decide)),(h.symm _ _ v7)⟩
theorem c37926505815546838122496 (v67:p 6 11) (v75:p 7 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,11,10,9,8,7,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v67,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v75,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c38369227673315875749888 (v23:p 1 12) (v69:p 6 13) (v75:p 7 13) : False:=by
  apply h.ban 1 [2,3,4,5,6,13,7,8,9,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v69,(h.symm _ _ v75),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v23)⟩
theorem c56668541909623818420224 (v57:p 5 8) (v74:p 7 12) (v75:p 7 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,8,9,10,11,12,7,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v57,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v74),v75,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c151115727451828646838272 (v77:p 8 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v77,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c302231454903657295773728 (v5:p 0 6) (v21:p 1 10) (v78:p 8 11) : False:=by
  apply h.ban 0 [6,5,4,3,2,1,10,9,8,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v21,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v78,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c302231454903659442208768 (v20:p 1 9) (v31:p 2 9) (v78:p 8 11) : False:=by
  apply h.ban 0 [1,9,2,3,4,5,6,7,8,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v20,(h.symm _ _ v31),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v78,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c302231454903674473545984 (v8:p 0 9) (v34:p 2 12) (v78:p 8 11) : False:=by
  apply h.ban 0 [9,10,11,8,7,6,5,4,3,2,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v8,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v78),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v34,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c302231454908059635154944 (v32:p 2 10) (v42:p 3 10) (v78:p 8 11) : False:=by
  apply h.ban 0 [1,2,10,3,4,5,6,7,8,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v32,(h.symm _ _ v42),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v78,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c302231454938843813249024 (v31:p 2 9) (v45:p 3 13) (v78:p 8 11) : False:=by
  apply h.ban 0 [1,2,9,10,11,8,7,6,5,4,3,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v31,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v78),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v45,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c302231463910858695901184 (v31:p 2 9) (v53:p 4 12) (v78:p 8 11) : False:=by
  apply h.ban 0 [1,2,9,10,11,8,7,6,5,4,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v31,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v78),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v53,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c302236067715575627907072 (v50:p 4 9) (v62:p 5 13) (v78:p 8 11) : False:=by
  apply h.ban 0 [1,2,3,4,9,10,11,8,7,6,5,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v50,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v78),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v62,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c302268636622180864491520 (v58:p 5 9) (v65:p 6 9) (v78:p 8 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,9,6,7,8,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v58,(h.symm _ _ v65),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v78,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c302305241879952131883008 (v66:p 6 10) (v78:p 8 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,10,9,8,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v66,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v78,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c302526603934736553345024 (v50:p 4 9) (v68:p 6 12) (v78:p 8 11) : False:=by
  apply h.ban 0 [1,2,3,4,9,10,11,8,7,6,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v50,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v78),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v68,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c302821750714015999328768 (v9:p 0 10) (v69:p 6 13) (v78:p 8 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,13,12,11,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v69,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ v78),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v9)⟩
theorem c604462909807314587353344 (v8:p 0 9) (v79:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,12,11,10,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v79,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v8)⟩
theorem c604462909807323179384832 (v21:p 1 10) (v33:p 2 11) (v79:p 8 12) : False:=by
  apply h.ban 0 [1,10,11,2,3,4,5,6,7,8,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v21,(h.rim 10 (by decide)),(h.symm _ _ v33),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v79,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c604462910937612540706816 (v42:p 3 10) (v50:p 4 9) (v79:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,10,9,4,5,6,7,8,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v42,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v50),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v79,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c604462927821715244318720 (v31:p 2 9) (v54:p 4 13) (v79:p 8 12) : False:=by
  apply h.ban 0 [1,2,9,10,11,12,8,7,6,5,4,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v31,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v79),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v54,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c604463200289490552750080 (v51:p 4 10) (v58:p 5 9) (v79:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,4,10,9,5,6,7,8,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v51,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v58),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v79,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c604500379756214309879808 (v59:p 5 10) (v65:p 6 9) (v79:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,10,9,6,7,8,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v59,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v65),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v79,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
end A5.Pen.P14

import A5Pack14C11
namespace A5.Pen.P14
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 14 p)
include h
theorem c19342813113834066795299840 (v10:p 0 11) (v84:p 9 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,9,13,12,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v84,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ v10)⟩
theorem c19342813113834066797395968 (v21:p 1 10) (v84:p 9 13) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,8,9,13,12,11,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v84,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v21)⟩
theorem c19342813113838464841809936 (v4:p 0 5) (v42:p 3 10) (v84:p 9 13) : False:=by
  apply h.ban 0 [1,2,3,10,11,12,13,9,8,7,6,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v42,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ v84),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v4)⟩
theorem c19342813113851667571277824 (v33:p 2 11) (v44:p 3 12) (v84:p 9 13) : False:=by
  apply h.ban 0 [1,2,11,12,3,4,5,6,7,8,9,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v33,(h.rim 11 (by decide)),(h.symm _ _ v44),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v84,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c19342813694798418726092800 (v52:p 4 11) (v59:p 5 10) (v84:p 9 13) : False:=by
  apply h.ban 0 [1,2,3,4,11,10,5,6,7,8,9,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v52,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v59),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v84,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c19342886900810361633505408 (v7:p 0 8) (v66:p 6 10) (v84:p 9 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,10,11,12,13,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v66,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ v84),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v7)⟩
theorem c19342886900810361633767424 (v18:p 1 7) (v66:p 6 10) (v84:p 9 13) : False:=by
  apply h.ban 1 [2,3,4,5,6,10,11,12,13,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v66,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ v84),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v18)⟩
theorem c19342962993629665685405696 (v61:p 5 12) (v67:p 6 11) (v84:p 9 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,12,11,6,7,8,9,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v61,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ v67),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v84,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c19352257846799806085726720 (v9:p 0 10) (v73:p 7 11) (v84:p 9 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,11,12,13,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v73,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ v84),(h.rim 9 (by decide)),(h.symm _ _ v9)⟩
theorem c19361702579765545376153600 (v74:p 7 12) (v84:p 9 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,12,11,10,9,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v74,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),v84,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c19645044568737724088975360 (v78:p 8 11) (v84:p 9 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,11,10,9,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v78,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),v84,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c29018942037233969838161920 (v72:p 7 10) (v83:p 9 12) (v84:p 9 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,10,11,12,9,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v72,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v83),v84,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c77371252455336267181195264 (v86:p 10 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,9,10,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),v86,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c154742504910672534366584832 (v22:p 1 11) (v87:p 10 13) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,8,9,10,13,12,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),v87,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ v22)⟩
theorem c154742504910672542952325128 (v3:p 0 4) (v33:p 2 11) (v87:p 10 13) : False:=by
  apply h.ban 0 [1,2,11,12,13,10,9,8,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v33,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ v87),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c154742504910690126549483520 (v20:p 1 9) (v44:p 3 12) (v87:p 10 13) : False:=by
  apply h.ban 0 [1,9,8,7,6,5,4,3,12,11,10,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v20,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v44,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),v87,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c154742504915176151169630208 (v34:p 2 12) (v52:p 4 11) (v87:p 10 13) : False:=by
  apply h.ban 0 [1,2,12,11,4,5,6,7,8,9,10,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v34,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ v52),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),v87,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c154742507216517742599340032 (v41:p 3 9) (v61:p 5 12) (v87:p 10 13) : False:=by
  apply h.ban 0 [1,2,3,9,8,7,6,5,12,11,10,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v41,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v61,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),v87,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c154742507225522742830825472 (v53:p 4 12) (v61:p 5 12) (v87:p 10 13) : False:=by
  apply h.ban 0 [1,2,3,4,12,5,6,7,8,9,10,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v53,(h.symm _ _ v61),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),v87,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c154742652484625124039065600 (v18:p 1 7) (v67:p 6 11) (v87:p 10 13) : False:=by
  apply h.ban 1 [2,3,4,5,6,11,12,13,10,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v67,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ v87),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v18)⟩
theorem c154752097217590863329230848 (v67:p 6 11) (v73:p 7 11) (v87:p 10 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,11,7,8,9,10,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v67,(h.symm _ _ v73),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),v87,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c154761394664834389094957056 (v58:p 5 9) (v74:p 7 12) (v87:p 10 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,9,8,7,12,11,10,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v58,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),v74,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),v87,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c154761689524509192296071168 (v68:p 6 12) (v74:p 7 12) (v87:p 10 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,12,7,8,9,10,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v68,(h.symm _ _ v74),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),v87,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c155346967820479848949743616 (v79:p 8 12) (v87:p 10 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,12,11,10,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v79,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),v87,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c174085318024506601166077952 (v23:p 1 12) (v84:p 9 13) (v87:p 10 13) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,8,9,13,10,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v84,(h.symm _ _ v87),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v23)⟩
theorem c618970019642690137449562112 (v89:p 11 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,9,10,11,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),v89,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
end A5.Pen.P14

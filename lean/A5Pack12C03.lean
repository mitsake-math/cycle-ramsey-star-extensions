import A5Pack12C02
namespace A5.Pen.P12
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 12 p)
include h
theorem c8804682956928 (v7:p 0 8) (v33:p 3 7) (v43:p 4 10) : False:=by
  apply h.ban 0 [1,2,3,7,6,5,4,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v33,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v43,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v7)⟩
theorem c8813272891392 (v34:p 3 8) (v43:p 4 10) : False:=by
  apply h.ban 0 [1,2,3,8,7,6,5,4,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v34,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v43,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c8830452760704 (v7:p 0 8) (v35:p 3 9) (v43:p 4 10) : False:=by
  apply h.ban 0 [1,2,3,9,10,4,5,6,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v35,(h.rim 9 (by decide)),(h.symm _ _ v43),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v7)⟩
theorem c8933531975808 (v7:p 0 8) (v37:p 3 11) (v43:p 4 10) : False:=by
  apply h.ban 0 [1,2,3,11,10,4,5,6,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v37,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v43),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v7)⟩
theorem c13194147921920 (v23:p 2 5) (v42:p 4 9) (v43:p 4 10) : False:=by
  apply h.ban 0 [1,2,5,6,7,8,9,4,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v23,(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v42),v43,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c17592186044448 (v5:p 0 6) (v44:p 4 11) : False:=by
  apply h.ban 0 [1,2,3,4,11,10,9,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v44,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v5)⟩
theorem c17592186060800 (v14:p 1 5) (v44:p 4 11) : False:=by
  apply h.ban 1 [2,3,4,11,10,9,8,7,6,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v44,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v14)⟩
theorem c17592194695168 (v18:p 1 9) (v23:p 2 5) (v44:p 4 11) : False:=by
  apply h.ban 0 [1,9,8,7,6,5,2,3,4,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v18,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v23),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v44,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c17592454479872 (v28:p 2 10) (v44:p 4 11) : False:=by
  apply h.ban 0 [1,2,10,9,8,7,6,5,4,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v28,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v44,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c17596481077248 (v16:p 1 7) (v32:p 3 6) (v44:p 4 11) : False:=by
  apply h.ban 1 [2,3,6,5,4,11,10,9,8,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),v32,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v44,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v16)⟩
theorem c17600776110080 (v17:p 1 8) (v33:p 3 7) (v44:p 4 11) : False:=by
  apply h.ban 1 [2,3,7,6,5,4,11,10,9,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),v33,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v44,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v17)⟩
theorem c17626545782784 (v35:p 3 9) (v44:p 4 11) : False:=by
  apply h.ban 0 [1,2,3,9,8,7,6,5,4,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v35,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v44,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c26392574033920 (v32:p 3 6) (v43:p 4 10) (v44:p 4 11) : False:=by
  apply h.ban 0 [1,2,3,6,7,8,9,10,4,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v32,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v43),v44,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c70368744177664 (v46:p 5 7) : False:=by
  apply h.ban 0 [1,2,3,4,5,7,8,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v46,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c140737521909768 (v3:p 0 4) (v25:p 2 7) (v47:p 5 8) : False:=by
  apply h.ban 0 [4,3,2,7,6,5,8,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v25,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v47,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c140746078289920 (v33:p 3 7) (v47:p 5 8) : False:=by
  apply h.ban 0 [1,2,3,7,6,5,8,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v33,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v47,(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c140771848126464 (v15:p 1 6) (v35:p 3 9) (v47:p 5 8) : False:=by
  apply h.ban 0 [1,6,7,8,5,4,3,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v47),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v35,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c140874927308864 (v6:p 0 7) (v37:p 3 11) (v47:p 5 8) : False:=by
  apply h.ban 0 [1,2,3,11,10,9,8,5,6,7] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v37,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ v47),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.symm _ _ v6)⟩
theorem c145135551643648 (v24:p 2 6) (v42:p 4 9) (v47:p 5 8) : False:=by
  apply h.ban 0 [1,2,6,7,8,5,4,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v24,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v47),(h.symm _ _ (h.rim 4 (by decide))),v42,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c149537876344832 (v32:p 3 6) (v43:p 4 10) (v47:p 5 8) : False:=by
  apply h.ban 0 [1,2,3,6,7,8,5,4,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v32,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v47),(h.symm _ _ (h.rim 4 (by decide))),v43,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c281474976841732 (v2:p 0 3) (v17:p 1 8) (v48:p 5 9) : False:=by
  apply h.ban 0 [3,2,1,8,7,6,5,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v2,(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v17,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v48,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c281474977235008 (v6:p 0 7) (v19:p 1 10) (v48:p 5 9) : False:=by
  apply h.ban 0 [7,8,9,5,4,3,2,1,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v6,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v48),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v19,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c281475010273280 (v13:p 1 4) (v25:p 2 7) (v48:p 5 9) : False:=by
  apply h.ban 0 [1,4,3,2,7,6,5,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v13,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v25,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v48,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c281475043819552 (v5:p 0 6) (v26:p 2 8) (v48:p 5 9) : False:=by
  apply h.ban 0 [6,7,8,2,3,4,5,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v26),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v48,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c281475245146144 (v5:p 0 6) (v28:p 2 10) (v48:p 5 9) : False:=by
  apply h.ban 0 [6,7,8,9,5,4,3,2,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v48),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v28,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c281475513614336 (v15:p 1 6) (v29:p 2 11) (v48:p 5 9) : False:=by
  apply h.ban 0 [1,6,7,8,9,5,4,3,2,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v48),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v29,(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c281492156579840 (v34:p 3 8) (v48:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,8,7,6,5,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v34,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v48,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c282574488338432 (v40:p 4 7) (v48:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,4,7,6,5,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v40,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v48,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c290271069732992 (v7:p 0 8) (v43:p 4 10) (v48:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,4,10,9,5,6,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v43,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v48),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v7)⟩
theorem c422216760033280 (v32:p 3 6) (v47:p 5 8) (v48:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,6,7,8,5,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v32,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v47),v48,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
theorem c562949953421344 (v5:p 0 6) (v49:p 5 10) : False:=by
  apply h.ban 0 [1,2,3,4,5,10,9,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v49,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v5)⟩
theorem c562950020538368 (v13:p 1 4) (v26:p 2 8) (v49:p 5 10) : False:=by
  apply h.ban 0 [1,4,3,2,8,7,6,5,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v13,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v26,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v49,(h.rim 10 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 11 (by decide))))⟩
end A5.Pen.P12

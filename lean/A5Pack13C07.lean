import A5Pack13C06
namespace A5.Pen.P13
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 13 p)
include h
theorem c2361183241434823131136 (v19:p 1 9) (v71:p 8 12) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,8,12,11,10,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v71,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v19)⟩
theorem c2361183241435896348676 (v2:p 0 3) (v30:p 2 10) (v71:p 8 12) : False:=by
  apply h.ban 0 [1,2,10,11,12,8,7,6,5,4,3] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v30,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v71),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ v2)⟩
theorem c2361183241709700530176 (v14:p 1 4) (v38:p 3 9) (v71:p 8 12) : False:=by
  apply h.ban 1 [2,3,9,10,11,12,8,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),v38,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v71),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v14)⟩
theorem c2361183241984712638464 (v27:p 2 7) (v39:p 3 10) (v71:p 8 12) : False:=by
  apply h.ban 0 [1,2,7,6,5,4,3,10,9,8,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v27,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v39,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v71,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c2361183382172310962192 (v4:p 0 5) (v47:p 4 10) (v71:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,4,10,11,12,8,7,6,5] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v47,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v71),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ v4)⟩
theorem c2361183522944159055872 (v35:p 3 6) (v48:p 4 11) (v71:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,6,5,4,11,10,9,8,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v35,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v48,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v71,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c2361192249733588975616 (v40:p 3 11) (v53:p 5 9) (v71:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,11,10,9,5,6,7,8,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v40,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v53),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v71,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c2361201273425518133248 (v44:p 4 7) (v54:p 5 10) (v71:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,4,7,6,5,10,9,8,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v44,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v54,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v71,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c2362336162939429454080 (v8:p 0 9) (v60:p 6 10) (v71:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,10,11,12,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v60,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v71),(h.rim 8 (by decide)),(h.symm _ _ v8)⟩
theorem c2363489084444036300800 (v61:p 6 11) (v71:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,11,10,9,8,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v61,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v71,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c2398076729582241710080 (v65:p 7 10) (v71:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,10,9,8,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v65,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v71,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c3542351322904537333760 (v59:p 6 9) (v70:p 8 11) (v71:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,9,10,11,8,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v59,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v70),v71,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c9444732965739290427392 (v73:p 9 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,9,11,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v73,(h.rim 11 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c18889465931478581903360 (v20:p 1 10) (v74:p 9 12) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,8,9,12,11,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v74,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v20)⟩
theorem c18889466072216069210144 (v5:p 0 6) (v47:p 4 10) (v74:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,4,10,11,12,9,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v47,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v74),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v5)⟩
theorem c18889466072218216693760 (v31:p 2 11) (v47:p 4 10) (v74:p 9 12) : False:=by
  apply h.ban 0 [1,2,11,10,4,5,6,7,8,9,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v31,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v47),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v74,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c18889466212953826000896 (v28:p 2 8) (v48:p 4 11) (v74:p 9 12) : False:=by
  apply h.ban 0 [1,2,8,7,6,5,4,11,10,9,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v28,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v48,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),v74,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c18889484086614578692096 (v47:p 4 10) (v54:p 5 10) (v74:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,4,10,5,6,7,8,9,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v47,(h.symm _ _ v54),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v74,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c18889501977867785863168 (v44:p 4 7) (v55:p 5 11) (v74:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,4,7,6,5,11,10,9,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v44,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v55,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),v74,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c18927512341130606804992 (v60:p 6 10) (v65:p 7 10) (v74:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,10,7,8,9,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v60,(h.symm _ _ v65),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v74,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c18963252907773419061248 (v66:p 7 11) (v74:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,11,10,9,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v66,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),v74,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
theorem c21250649172913405558784 (v21:p 1 11) (v71:p 8 12) (v74:p 9 12) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,8,12,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v71,(h.symm _ _ v74),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v21)⟩
theorem c75557863725914323419136 (v76:p 10 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,9,10,12] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),v76,(h.symm _ _ (h.symm _ _ (h.rim 12 (by decide))))⟩
end A5.Pen.P13

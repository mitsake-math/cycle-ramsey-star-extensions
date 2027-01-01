import A5Pack14C10
namespace A5.Pen.P14
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 14 p)
include h
theorem c604610483759904263766016 (v67:p 6 11) (v79:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,11,10,9,8,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v67,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v79,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c605053205617673293005824 (v10:p 0 11) (v69:p 6 13) (v79:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,13,12,8,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v69,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ v79),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v10)⟩
theorem c609185276290184232566784 (v72:p 7 10) (v79:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,10,9,8,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v72,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v79,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c613907642773053877780992 (v9:p 0 10) (v73:p 7 11) (v79:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,11,12,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v73,(h.rim 11 (by decide)),(h.symm _ _ v79),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v9)⟩
theorem c642241841670271749063168 (v9:p 0 10) (v75:p 7 13) (v79:p 8 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,13,12,8,9,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v75,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ v79),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v9)⟩
theorem c1208925819614629174706688 (v9:p 0 10) (v80:p 8 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,13,12,11,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v80,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v9)⟩
theorem c1208925819614629175754752 (v20:p 1 9) (v80:p 8 13) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,8,13,12,11,10,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v80,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v20)⟩
theorem c1208925819614629183094816 (v5:p 0 6) (v23:p 1 12) (v80:p 8 13) : False:=by
  apply h.ban 0 [6,5,4,3,2,1,12,11,10,9,8,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v5,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v23,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v80,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1208925819616828206350336 (v23:p 1 12) (v41:p 3 9) (v80:p 8 13) : False:=by
  apply h.ban 0 [1,12,11,10,9,3,4,5,6,7,8,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v23,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v41),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v80,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1208925819632221629186048 (v28:p 2 6) (v44:p 3 12) (v80:p 8 13) : False:=by
  apply h.ban 0 [1,2,6,5,4,3,12,11,10,9,8,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v28,(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v44,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v80,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1208925820740546261417984 (v34:p 2 12) (v50:p 4 9) (v80:p 8 13) : False:=by
  apply h.ban 0 [1,2,12,11,10,9,4,5,6,7,8,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v34,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v50),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v80,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1208925821884021174435840 (v44:p 3 12) (v51:p 4 10) (v80:p 8 13) : False:=by
  apply h.ban 0 [1,2,3,12,11,10,4,5,6,7,8,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v44,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v51),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v80,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1208925824118778557890560 (v39:p 3 7) (v52:p 4 11) (v80:p 8 13) : False:=by
  apply h.ban 0 [1,2,3,7,6,5,4,11,10,9,8,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v39,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),v52,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v80,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1208962722109975848550400 (v53:p 4 12) (v65:p 6 9) (v80:p 8 13) : False:=by
  apply h.ban 0 [1,2,3,4,12,11,10,9,6,7,8,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v53,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v65),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v80,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1208999606590924012913664 (v10:p 0 11) (v66:p 6 10) (v80:p 8 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,10,9,8,13,12,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v66,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v80,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ v10)⟩
theorem c1209220967519808527532032 (v68:p 6 12) (v80:p 8 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,12,11,10,9,8,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v68,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v80,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1213648186097498819920000 (v7:p 0 8) (v72:p 7 10) (v80:p 8 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,10,11,12,13,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v72,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ v80),(h.symm _ _ v7)⟩
theorem c1213648186097498824114176 (v22:p 1 11) (v72:p 7 10) (v80:p 8 13) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,10,9,8,13,12,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v72,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v80,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ v22)⟩
theorem c1218370552580368465133568 (v73:p 7 11) (v80:p 8 13) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,11,10,9,8,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v73,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),v80,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c4835703278458516698824704 (v82:p 9 11) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,9,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v82,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9671406556917033397649920 (v9:p 0 10) (v83:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,8,9,12,11,10] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v83,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v9)⟩
theorem c9671406556921431444160520 (v3:p 0 4) (v42:p 3 10) (v83:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,10,11,12,9,8,7,6,5,4] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v42,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v83),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ v3)⟩
theorem c9671406556952217771835392 (v21:p 1 10) (v45:p 3 13) (v83:p 9 12) : False:=by
  apply h.ban 0 [1,10,11,12,9,8,7,6,5,4,3,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v21,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v83),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v45,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9671406561429429118042112 (v43:p 3 11) (v52:p 4 11) (v83:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,11,4,5,6,7,8,9,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v43,(h.symm _ _ v52),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v83,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9671407133377785701072928 (v5:p 0 6) (v59:p 5 10) (v83:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,10,11,12,9,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v59,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v83),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v5)⟩
theorem c9671411168607449871548416 (v42:p 3 10) (v62:p 5 13) (v83:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,10,11,12,9,8,7,6,5,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v42,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.symm _ _ v83),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v62,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9671554131432573027483648 (v49:p 4 8) (v67:p 6 11) (v83:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,4,8,7,6,11,10,9,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v49,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),v67,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),v83,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9671555283791127680909312 (v60:p 5 11) (v67:p 6 11) (v83:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,11,6,7,8,9,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v60,(h.symm _ _ v67),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v83,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9676202710376197881069568 (v66:p 6 10) (v72:p 7 10) (v83:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,10,7,8,9,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),v66,(h.symm _ _ v72),(h.rim 7 (by decide)),(h.rim 8 (by decide)),v83,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9680851289882772688076800 (v73:p 7 11) (v83:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,11,10,9,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v73,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),v83,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c9709185488779990559360000 (v10:p 0 11) (v75:p 7 13) (v83:p 9 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,6,7,13,12,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),v75,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ v83),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v10)⟩
theorem c10880332376531662576549888 (v22:p 1 11) (v80:p 8 13) (v83:p 9 12) : False:=by
  apply h.ban 1 [2,3,4,5,6,7,8,13,12,9,10,11] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),v80,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ v83),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v22)⟩
end A5.Pen.P14

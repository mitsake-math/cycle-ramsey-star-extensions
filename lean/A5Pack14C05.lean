import A5Pack14C04
namespace A5.Pen.P14
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 14 p)
include h
theorem c288230376151973896 (v3:p 0 4) (v18:p 1 7) (v58:p 5 9) : False:=by
  apply h.ban 0 [4,3,2,1,7,6,5,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v18,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v58,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c288230376151974016 (v7:p 0 8) (v18:p 1 7) (v58:p 5 9) : False:=by
  apply h.ban 0 [8,7,1,2,3,4,5,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v7,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ v18),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v58,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c288230376152236036 (v2:p 0 3) (v19:p 1 8) (v58:p 5 9) : False:=by
  apply h.ban 0 [3,2,1,8,7,6,5,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v2,(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v19,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v58,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c288230376153808960 (v6:p 0 7) (v21:p 1 10) (v58:p 5 9) : False:=by
  apply h.ban 0 [7,8,9,5,4,3,2,1,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v6,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v58),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v21,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c288230376420147328 (v7:p 0 8) (v28:p 2 6) (v58:p 5 9) : False:=by
  apply h.ban 0 [8,7,6,2,3,4,5,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v7,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v28),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v58,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c288230376688615424 (v15:p 1 4) (v29:p 2 7) (v58:p 5 9) : False:=by
  apply h.ban 0 [1,4,3,2,7,6,5,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v29,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v58,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c288230384741777408 (v17:p 1 6) (v33:p 2 11) (v58:p 5 9) : False:=by
  apply h.ban 0 [1,6,7,8,9,5,4,3,2,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v17,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v58),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v33,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c288231475663339520 (v40:p 3 8) (v58:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,8,7,6,5,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v40,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v58,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c288265560523800704 (v7:p 0 8) (v45:p 3 13) (v58:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,13,12,11,10,9,5,6,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v45,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v58),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v7)⟩
theorem c288511851128422400 (v48:p 4 7) (v58:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,4,7,6,5,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v48,(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v58,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c297237575406452864 (v7:p 0 8) (v53:p 4 12) (v58:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,4,12,11,10,9,5,6,7,8] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v53,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ v58),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v7)⟩
theorem c432345839105474560 (v38:p 3 6) (v57:p 5 8) (v58:p 5 9) : False:=by
  apply h.ban 0 [1,2,3,6,7,8,5,9,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v38,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.symm _ _ v57),v58,(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c576460752303554688 (v7:p 0 8) (v17:p 1 6) (v59:p 5 10) : False:=by
  apply h.ban 0 [8,7,6,1,2,3,4,5,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v7,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v17),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v59,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c576460752303947784 (v3:p 0 4) (v19:p 1 8) (v59:p 5 10) : False:=by
  apply h.ban 0 [4,3,2,1,8,7,6,5,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v19,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v59,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c576460753377198080 (v15:p 1 4) (v30:p 2 8) (v59:p 5 10) : False:=by
  apply h.ban 0 [1,4,3,2,8,7,6,5,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v30,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v59,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c576461027182379008 (v20:p 1 9) (v38:p 3 6) (v59:p 5 10) : False:=by
  apply h.ban 0 [1,9,8,7,6,3,4,5,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v20,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v38),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v59,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c576462951326679040 (v41:p 3 9) (v59:p 5 10) : False:=by
  apply h.ban 0 [1,2,3,9,8,7,6,5,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v41,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v59,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c576469548396576768 (v17:p 1 6) (v43:p 3 11) (v59:p 5 10) : False:=by
  apply h.ban 0 [1,6,7,8,9,10,5,4,3,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v17,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.symm _ _ v59),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v43,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c577023702256844800 (v49:p 4 8) (v59:p 5 10) : False:=by
  apply h.ban 0 [1,2,3,4,8,7,6,5,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v49,(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v59,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c577586652478701568 (v28:p 2 6) (v50:p 4 9) (v59:p 5 10) : False:=by
  apply h.ban 0 [1,2,6,7,8,9,4,5,10,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v28,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v50),(h.rim 4 (by decide)),v59,(h.rim 10 (by decide)),(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c585467951558164736 (v8:p 0 9) (v53:p 4 12) (v59:p 5 10) : False:=by
  apply h.ban 0 [1,2,3,4,12,11,10,5,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v53,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ v59),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v8)⟩
theorem c1152921504607895560 (v3:p 0 4) (v20:p 1 9) (v60:p 5 11) : False:=by
  apply h.ban 0 [4,3,2,1,9,8,7,6,5,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v20,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v60,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1152921504608944132 (v2:p 0 3) (v21:p 1 10) (v60:p 5 11) : False:=by
  apply h.ban 0 [3,2,1,10,9,8,7,6,5,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v2,(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v21,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v60,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1152921504615235648 (v6:p 0 7) (v23:p 1 12) (v60:p 5 11) : False:=by
  apply h.ban 0 [7,8,9,10,11,5,4,3,2,1,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v6,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v60),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),(h.symm _ _ (h.rim 1 (by decide))),v23,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1152921506754363392 (v15:p 1 4) (v31:p 2 9) (v60:p 5 11) : False:=by
  apply h.ban 0 [1,4,3,2,9,8,7,6,5,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v15,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v31,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v60,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1152921538966716416 (v17:p 1 6) (v35:p 2 13) (v60:p 5 11) : False:=by
  apply h.ban 0 [1,6,7,8,9,10,11,5,4,3,2,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),v17,(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v60),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v35,(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1152925902653358080 (v42:p 3 10) (v60:p 5 11) : False:=by
  apply h.ban 0 [1,2,3,10,9,8,7,6,5,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),v42,(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v60,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1152939097329762304 (v29:p 2 7) (v44:p 3 12) (v60:p 5 11) : False:=by
  apply h.ban 0 [1,2,7,8,9,10,11,5,4,3,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),v29,(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.rim 9 (by decide)),(h.rim 10 (by decide)),(h.symm _ _ v60),(h.symm _ _ (h.rim 4 (by decide))),(h.symm _ _ (h.rim 3 (by decide))),v44,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1154047404513689600 (v50:p 4 9) (v60:p 5 11) : False:=by
  apply h.ban 0 [1,2,3,4,9,8,7,6,5,11,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v50,(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v60,(h.rim 11 (by decide)),(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
theorem c1170935903116329216 (v8:p 0 9) (v54:p 4 13) (v60:p 5 11) : False:=by
  apply h.ban 0 [1,2,3,4,13,12,11,5,6,7,8,9] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),v54,(h.symm _ _ (h.rim 12 (by decide))),(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ v60),(h.rim 5 (by decide)),(h.rim 6 (by decide)),(h.rim 7 (by decide)),(h.rim 8 (by decide)),(h.symm _ _ v8)⟩
theorem c2305843009213693984 (v5:p 0 6) (v61:p 5 12) : False:=by
  apply h.ban 0 [1,2,3,4,5,12,11,10,9,8,7,6] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨(h.rim 0 (by decide)),(h.rim 1 (by decide)),(h.rim 2 (by decide)),(h.rim 3 (by decide)),(h.rim 4 (by decide)),v61,(h.symm _ _ (h.rim 11 (by decide))),(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ v5)⟩
theorem c2305843017803628552 (v3:p 0 4) (v33:p 2 11) (v61:p 5 12) : False:=by
  apply h.ban 0 [4,3,2,11,10,9,8,7,6,5,12,13] rfl (by decide) (by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact ⟨v3,(h.symm _ _ (h.rim 3 (by decide))),(h.symm _ _ (h.rim 2 (by decide))),v33,(h.symm _ _ (h.rim 10 (by decide))),(h.symm _ _ (h.rim 9 (by decide))),(h.symm _ _ (h.rim 8 (by decide))),(h.symm _ _ (h.rim 7 (by decide))),(h.symm _ _ (h.rim 6 (by decide))),(h.symm _ _ (h.rim 5 (by decide))),v61,(h.rim 12 (by decide)),(h.symm _ _ (h.symm _ _ (h.rim 13 (by decide))))⟩
end A5.Pen.P14

import A5Pack11T00
namespace A5.Pen.P11
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 11 p)
include h
theorem t16 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) (v33 : ¬ p 3 10) (v37 : ¬ p 4 8) (v16 : ¬ p 1 8) : False:=by
  by_cases v31:p 3 8
  · exact t17 h v3 v6 v30 v33 v37 v16 v31
  · exact t18 h v3 v6 v30 v33 v37 v16 v31
def b15 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,6),.absent (0,7),.absent (0,9),.absent (1,3),.absent (1,10),.absent (2,4),.absent (2,10),.absent (3,5),.absent (3,7),.absent (3,9),.absent (3,10),.absent (4,6),.absent (4,8),.absent (5,7),.absent (6,8),.absent (7,9),.absent (7,10),.absent (8,10),.excl (1,4) (2,6),.excl (5,8) (6,10),.excl (0,3) (1,9),.excl (2,5) (4,10),.excl (1,6) (2,8),.excl (1,5) (3,6),.excl (0,8) (2,9),.excl (4,7) (5,9),.excl (5,10) (6,9),.excl (1,7) (3,8),.excl (0,5) (4,9),.one (0,1),.one (0,10),.one (1,2),.one (1,8),.one (2,3),.one (2,7),.one (3,4),.one (4,5),.one (5,6),.one (6,7),.one (7,8),.one (8,9),.one (9,10)]
theorem t15 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) (v33 : ¬ p 3 10) (v37 : ¬ p 4 8) (v16 : p 1 8) : False:=by
  apply Pack.contradiction h b15
  · exact ⟨(fun v1 => c2 h v1),v3,(fun v5 => c65568 h v5 v16),v6,(fun v8 => c256 h v8),(fun v11 => c2048 h v11),(fun v18 => c262144 h v18),(fun v20 => c1048576 h v20),(fun v26 => c67174400 h v16 v26),(fun v28 => c268435456 h v28),v30,(fun v32 => c4295032832 h v16 v32),v33,(fun v35 => c34359738368 h v35),v37,(fun v41 => c2199023255552 h v41),(fun v46 => c70368744177664 h v46),(fun v50 => c1125899906842624 h v50),(fun v51 => c2251799813750784 h v16 v51),(fun v53 => c9007199254740992 h v53),(fun v12 v22 => c4198400 h v12 v22),(fun v42 v48 => c285873023221760 h v42 v48),(fun v2 v17 => c196612 h v2 v16 v17),(fun v21 v39 => c549757976576 h v16 v21 v39),(fun v14 v24 => c16793600 h v14 v24),(fun v13 v29 => c536879104 h v13 v29),(fun v7 v25 => c33554560 h v7 v25),(fun v36 v43 => c8864812498944 h v36 v43),(fun v44 v47 => c158329674465280 h v16 v44 v47),(fun v15 v31 => c2147516416 h v15 v31),(fun v4 v38 => c274877906960 h v4 v38),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t14 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) (v33 : ¬ p 3 10) (v37 : ¬ p 4 8) : False:=by
  by_cases v16:p 1 8
  · exact t15 h v3 v6 v30 v33 v37 v16
  · exact t16 h v3 v6 v30 v33 v37 v16
def b13 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,7),.absent (0,9),.absent (1,3),.absent (1,10),.absent (2,4),.absent (2,7),.absent (3,5),.absent (3,6),.absent (3,7),.absent (3,10),.absent (4,6),.absent (5,7),.absent (5,10),.absent (6,8),.absent (6,9),.absent (7,9),.absent (8,10),.excl (1,4) (2,6),.excl (0,6) (1,9),.excl (1,6) (2,8),.excl (0,8) (2,9),.excl (1,8) (2,10),.excl (5,8) (6,10),.excl (0,3) (1,5),.excl (4,7) (5,9),.excl (2,5) (4,9),.excl (3,8) (4,10),.excl (0,5) (1,7),.one (0,1),.one (0,10),.one (1,2),.one (2,3),.one (3,4),.one (3,9),.one (4,5),.one (4,8),.one (5,6),.one (6,7),.one (7,8),.one (7,10),.one (8,9),.one (9,10)]
theorem t13 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) (v33 : ¬ p 3 10) (v37 : p 4 8) : False:=by
  apply Pack.contradiction h b13
  · exact ⟨(fun v1 => c2 h v1),v3,v6,(fun v8 => c256 h v8),(fun v11 => c2048 h v11),(fun v18 => c262144 h v18),(fun v20 => c1048576 h v20),(fun v23 => c137447342080 h v23 v37),(fun v28 => c268435456 h v28),(fun v29 => c137975824384 h v29 v37),v30,v33,(fun v35 => c34359738368 h v35),(fun v41 => c2199023255552 h v41),(fun v44 => c17729624997888 h v37 v44),(fun v46 => c70368744177664 h v46),(fun v47 => c140874927308800 h v37 v47),(fun v50 => c1125899906842624 h v50),(fun v53 => c9007199254740992 h v53),(fun v12 v22 => c4198400 h v12 v22),(fun v5 v17 => c137439084576 h v5 v17 v37),(fun v14 v24 => c16793600 h v14 v24),(fun v7 v25 => c33554560 h v7 v25),(fun v16 v26 => c67174400 h v16 v26),(fun v42 v48 => c285873023221760 h v42 v48),(fun v2 v13 => c8196 h v2 v13),(fun v36 v43 => c8864812498944 h v36 v43),(fun v21 v38 => c412318957568 h v21 v37 v38),(fun v31 v39 => c551903297536 h v31 v39),(fun v4 v15 => c32784 h v4 v15),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t12 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) (v33 : ¬ p 3 10) : False:=by
  by_cases v37:p 4 8
  · exact t13 h v3 v6 v30 v33 v37
  · exact t14 h v3 v6 v30 v33 v37
def b11 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,7),.absent (0,9),.absent (1,3),.absent (1,4),.absent (1,9),.absent (1,10),.absent (2,4),.absent (2,8),.absent (3,5),.absent (3,7),.absent (4,6),.absent (5,7),.absent (6,8),.absent (7,9),.absent (8,10),.excl (1,8) (2,10),.excl (1,5) (3,6),.excl (4,8) (6,9),.excl (5,8) (6,10),.excl (5,9) (7,10),.excl (0,3) (2,9),.excl (2,6) (4,7),.excl (1,6) (5,10),.excl (1,7) (3,8),.excl (2,7) (3,9),.excl (0,6) (4,10),.one (0,1),.one (0,8),.one (0,10),.one (1,2),.one (2,3),.one (2,5),.one (3,4),.one (3,10),.one (4,5),.one (4,9),.one (5,6),.one (6,7),.one (7,8),.one (8,9),.one (9,10)]
theorem t11 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) (v33 : p 3 10) : False:=by
  apply Pack.contradiction h b11
  · exact ⟨(fun v1 => c2 h v1),v3,(fun v4 => c8589934608 h v4 v33),v6,(fun v8 => c256 h v8),(fun v11 => c2048 h v11),(fun v12 => c8589938688 h v12 v33),(fun v17 => c8590065664 h v17 v33),(fun v18 => c262144 h v18),(fun v20 => c1048576 h v20),(fun v24 => c8606711808 h v24 v33),(fun v28 => c268435456 h v28),v30,(fun v35 => c34359738368 h v35),(fun v41 => c2199023255552 h v41),(fun v46 => c70368744177664 h v46),(fun v50 => c1125899906842624 h v50),(fun v53 => c9007199254740992 h v53),(fun v16 v26 => c67174400 h v16 v26),(fun v13 v29 => c536879104 h v13 v29),(fun v37 v47 => c140874927308800 h v37 v47),(fun v42 v48 => c285873023221760 h v42 v48),(fun v43 v51 => c2260595906707456 h v43 v51),(fun v2 v25 => c33554436 h v2 v25),(fun v22 v36 => c68723671040 h v22 v36),(fun v14 v44 => c17592186060800 h v14 v44),(fun v15 v31 => c2147516416 h v15 v31),(fun v23 v32 => c4303355904 h v23 v32),(fun v5 v39 => c549755813920 h v5 v39),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t10 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) : False:=by
  by_cases v33:p 3 10
  · exact t11 h v3 v6 v30 v33
  · exact t12 h v3 v6 v30 v33
def b9 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,7),.absent (0,9),.absent (1,3),.absent (1,6),.absent (1,10),.absent (2,4),.absent (2,5),.absent (3,5),.absent (4,6),.absent (4,9),.absent (5,7),.absent (5,8),.absent (6,8),.absent (7,9),.absent (8,10),.excl (0,3) (1,5),.excl (1,8) (2,10),.excl (1,9) (3,10),.excl (5,9) (7,10),.excl (0,8) (2,9),.excl (2,7) (3,9),.excl (2,6) (4,7),.excl (3,6) (4,8),.excl (0,5) (1,7),.excl (2,8) (6,10),.excl (3,8) (4,10),.excl (5,10) (6,9),.one (0,1),.one (0,6),.one (0,10),.one (1,2),.one (1,4),.one (2,3),.one (3,4),.one (3,7),.one (4,5),.one (5,6),.one (6,7),.one (7,8),.one (8,9),.one (9,10)]
theorem t9 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : p 3 7) : False:=by
  apply Pack.contradiction h b9
  · exact ⟨(fun v1 => c2 h v1),v3,v6,(fun v8 => c256 h v8),(fun v11 => c2048 h v11),(fun v14 => c1073758208 h v14 v30),(fun v18 => c262144 h v18),(fun v20 => c1048576 h v20),(fun v21 => c1075838976 h v21 v30),(fun v28 => c268435456 h v28),(fun v35 => c34359738368 h v35),(fun v38 => c275951648768 h v30 v38),(fun v41 => c2199023255552 h v41),(fun v42 => c4399120252928 h v30 v42),(fun v46 => c70368744177664 h v46),(fun v50 => c1125899906842624 h v50),(fun v53 => c9007199254740992 h v53),(fun v2 v13 => c8196 h v2 v13),(fun v16 v26 => c67174400 h v16 v26),(fun v17 v33 => c8590065664 h v17 v33),(fun v43 v51 => c2260595906707456 h v43 v51),(fun v7 v25 => c33554560 h v7 v25),(fun v23 v32 => c4303355904 h v23 v32),(fun v22 v36 => c68723671040 h v22 v36),(fun v29 v37 => c137975824384 h v29 v37),(fun v4 v15 => c32784 h v4 v15),(fun v24 v48 => c281476067229696 h v24 v30 v48),(fun v31 v39 => c551903297536 h v31 v39),(fun v44 v47 => c158330748141568 h v30 v44 v47),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
end A5.Pen.P11

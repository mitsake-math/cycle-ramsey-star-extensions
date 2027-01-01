import A5Pack11T01
namespace A5.Pen.P11
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 11 p)
include h
theorem t8 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) : False:=by
  by_cases v30:p 3 7
  · exact t9 h v3 v6 v30
  · exact t10 h v3 v6 v30
def b7 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,9),.absent (1,3),.absent (1,9),.absent (1,10),.absent (2,4),.absent (2,8),.absent (3,5),.absent (4,6),.absent (5,7),.absent (5,10),.absent (6,8),.absent (6,9),.absent (7,9),.absent (8,10),.excl (0,3) (1,5),.excl (2,6) (4,7),.excl (0,8) (2,9),.excl (2,5) (3,7),.excl (1,4) (3,10),.excl (3,6) (4,8),.excl (1,8) (7,10),.excl (0,5) (1,7),.excl (0,6) (2,7),.excl (1,6) (5,9),.excl (2,10) (3,9),.excl (3,8) (4,10),.excl (5,8) (6,10),.one (0,1),.one (0,7),.one (0,10),.one (1,2),.one (2,3),.one (3,4),.one (4,5),.one (4,9),.one (5,6),.one (6,7),.one (7,8),.one (8,9),.one (9,10)]
theorem t7 (v3 : ¬ p 0 4) (v6 : p 0 7) : False:=by
  apply Pack.contradiction h b7
  · exact ⟨(fun v1 => c2 h v1),v3,(fun v8 => c256 h v8),(fun v11 => c2048 h v11),(fun v17 => c131136 h v6 v17),(fun v18 => c262144 h v18),(fun v20 => c1048576 h v20),(fun v24 => c16777280 h v6 v24),(fun v28 => c268435456 h v28),(fun v35 => c34359738368 h v35),(fun v41 => c2199023255552 h v41),(fun v44 => c17592186044480 h v6 v44),(fun v46 => c70368744177664 h v46),(fun v47 => c140737488355392 h v6 v47),(fun v50 => c1125899906842624 h v50),(fun v53 => c9007199254740992 h v53),(fun v2 v13 => c8196 h v2 v13),(fun v22 v36 => c68723671040 h v22 v36),(fun v7 v25 => c33554560 h v7 v25),(fun v21 v30 => c1075838976 h v21 v30),(fun v12 v33 => c8589938688 h v12 v33),(fun v29 v37 => c137975824384 h v29 v37),(fun v16 v51 => c2251799813750784 h v16 v51),(fun v4 v15 => c32784 h v4 v15),(fun v5 v23 => c8388640 h v5 v23),(fun v14 v43 => c8796093038656 h v6 v14 v43),(fun v26 v32 => c4362076224 h v6 v26 v32),(fun v31 v39 => c551903297536 h v31 v39),(fun v42 v48 => c285873023221760 h v42 v48),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t6 (v3 : ¬ p 0 4) : False:=by
  by_cases v6:p 0 7
  · exact t7 h v3 v6
  · exact t8 h v3 v6
def b5 : List Pack.Bin:=[.absent (0,2),.absent (0,9),.absent (1,3),.absent (1,6),.absent (1,10),.absent (2,4),.absent (2,5),.absent (2,6),.absent (2,9),.absent (2,10),.absent (3,5),.absent (3,9),.absent (4,6),.absent (5,7),.absent (6,8),.absent (7,9),.absent (8,10),.excl (4,7) (5,9),.excl (0,8) (6,10),.excl (0,3) (1,5),.excl (1,4) (3,10),.excl (3,7) (5,8),.excl (1,8) (7,10),.excl (0,5) (1,7),.excl (0,7) (1,9),.excl (0,6) (2,7),.excl (3,6) (4,8),.excl (2,8) (4,9),.excl (3,8) (4,10),.one (0,1),.one (0,4),.one (0,10),.one (1,2),.one (2,3),.one (3,4),.one (4,5),.one (5,6),.one (5,10),.one (6,7),.one (6,9),.one (7,8),.one (8,9),.one (9,10)]
theorem t5 (v3 : p 0 4) (v22 : ¬ p 2 6) (v25 : ¬ p 2 9) : False:=by
  apply Pack.contradiction h b5
  · exact ⟨(fun v1 => c2 h v1),(fun v8 => c256 h v8),(fun v11 => c2048 h v11),(fun v14 => c16392 h v3 v14),(fun v18 => c262144 h v18),(fun v20 => c1048576 h v20),(fun v21 => c2097160 h v3 v21),v22,v25,(fun v26 => c67108872 h v3 v26),(fun v28 => c268435456 h v28),(fun v32 => c4294967304 h v3 v32),(fun v35 => c34359738368 h v35),(fun v41 => c2199023255552 h v41),(fun v46 => c70368744177664 h v46),(fun v50 => c1125899906842624 h v50),(fun v53 => c9007199254740992 h v53),(fun v36 v43 => c8864812498944 h v36 v43),(fun v7 v48 => c281474976710784 h v7 v48),(fun v2 v13 => c8196 h v2 v13),(fun v12 v33 => c8589938688 h v12 v33),(fun v30 v42 => c4399120252928 h v30 v42),(fun v16 v51 => c2251799813750784 h v16 v51),(fun v4 v15 => c32784 h v4 v15),(fun v6 v17 => c131136 h v6 v17),(fun v5 v23 => c8388640 h v5 v23),(fun v29 v37 => c137975824384 h v29 v37),(fun v24 v38 => c274894684160 h v24 v38),(fun v31 v39 => c551903297536 h v31 v39),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
def b4 : List Pack.Bin:=[.absent (0,2),.absent (0,3),.absent (0,8),.absent (0,9),.absent (1,3),.absent (1,5),.absent (1,6),.absent (1,7),.absent (1,8),.absent (1,10),.absent (2,4),.absent (2,5),.absent (2,6),.absent (2,10),.absent (3,5),.absent (3,8),.absent (3,9),.absent (3,10),.absent (4,6),.absent (4,10),.absent (5,7),.absent (5,10),.absent (6,8),.absent (7,9),.absent (8,10),.excl (4,7) (5,9),.excl (0,7) (6,9),.excl (0,5) (4,9),.excl (3,7) (5,8),.excl (0,6) (2,7),.excl (3,6) (4,8),.excl (1,4) (2,8),.excl (1,9) (7,10),.one (0,1),.one (0,4),.one (0,10),.one (1,2),.one (2,3),.one (2,9),.one (3,4),.one (4,5),.one (5,6),.one (6,7),.one (6,10),.one (7,8),.one (8,9),.one (9,10)]
theorem t4 (v3 : p 0 4) (v22 : ¬ p 2 6) (v25 : p 2 9) : False:=by
  apply Pack.contradiction h b4
  · exact ⟨(fun v1 => c2 h v1),(fun v2 => c33554436 h v2 v25),(fun v7 => c33554560 h v7 v25),(fun v8 => c256 h v8),(fun v11 => c2048 h v11),(fun v13 => c33562632 h v3 v13 v25),(fun v14 => c16392 h v3 v14),(fun v15 => c33587200 h v15 v25),(fun v16 => c33619976 h v3 v16 v25),(fun v18 => c262144 h v18),(fun v20 => c1048576 h v20),(fun v21 => c2097160 h v3 v21),v22,(fun v26 => c67108872 h v3 v26),(fun v28 => c268435456 h v28),(fun v31 => c2181038088 h v3 v25 v31),(fun v32 => c4294967304 h v3 v32),(fun v33 => c8623489032 h v3 v25 v33),(fun v35 => c34359738368 h v35),(fun v39 => c549789368320 h v25 v39),(fun v41 => c2199023255552 h v41),(fun v44 => c17592219598856 h v3 v25 v44),(fun v46 => c70368744177664 h v46),(fun v50 => c1125899906842624 h v50),(fun v53 => c9007199254740992 h v53),(fun v36 v43 => c8864812498944 h v36 v43),(fun v6 v47 => c140737488355392 h v6 v47),(fun v4 v38 => c274877906960 h v4 v38),(fun v30 v42 => c4399120252928 h v30 v42),(fun v5 v23 => c8388640 h v5 v23),(fun v29 v37 => c137975824384 h v29 v37),(fun v12 v24 => c50335744 h v12 v24 v25),(fun v17 v51 => c2251799847370752 h v17 v25 v51),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t3 (v3 : p 0 4) (v22 : ¬ p 2 6) : False:=by
  by_cases v25:p 2 9
  · exact t4 h v3 v22 v25
  · exact t5 h v3 v22 v25
def b2 : List Pack.Bin:=[.absent (0,2),.absent (0,5),.absent (0,9),.absent (1,3),.absent (1,4),.absent (1,5),.absent (1,6),.absent (1,7),.absent (1,10),.absent (2,4),.absent (2,5),.absent (2,10),.absent (3,5),.absent (3,7),.absent (3,8),.absent (3,9),.absent (3,10),.absent (4,6),.absent (4,7),.absent (5,7),.absent (5,10),.absent (6,8),.absent (7,9),.absent (8,10),.excl (0,8) (2,9),.excl (0,7) (6,9),.excl (0,6) (1,8),.excl (2,7) (4,8),.excl (5,9) (7,10),.excl (2,8) (4,9),.excl (5,8) (6,10),.excl (0,3) (1,9),.excl (3,6) (4,10),.one (0,1),.one (0,4),.one (0,10),.one (1,2),.one (2,3),.one (2,6),.one (3,4),.one (4,5),.one (5,6),.one (6,7),.one (7,8),.one (8,9),.one (9,10)]
theorem t2 (v3 : p 0 4) (v22 : p 2 6) : False:=by
  apply Pack.contradiction h b2
  · exact ⟨(fun v1 => c2 h v1),(fun v4 => c4194320 h v4 v22),(fun v8 => c256 h v8),(fun v11 => c2048 h v11),(fun v12 => c4198400 h v12 v22),(fun v13 => c4202504 h v3 v13 v22),(fun v14 => c16392 h v3 v14),(fun v15 => c4227080 h v3 v15 v22),(fun v18 => c262144 h v18),(fun v20 => c1048576 h v20),(fun v21 => c2097160 h v3 v21),(fun v26 => c67108872 h v3 v26),(fun v28 => c268435456 h v28),(fun v30 => c1077936136 h v3 v22 v30),(fun v31 => c2151677952 h v22 v31),(fun v32 => c4294967304 h v3 v32),(fun v33 => c8594128904 h v3 v22 v33),(fun v35 => c34359738368 h v35),(fun v36 => c68723671040 h v22 v36),(fun v41 => c2199023255552 h v41),(fun v44 => c17592190238728 h v3 v22 v44),(fun v46 => c70368744177664 h v46),(fun v50 => c1125899906842624 h v50),(fun v53 => c9007199254740992 h v53),(fun v7 v25 => c33554560 h v7 v25),(fun v6 v47 => c140737488355392 h v6 v47),(fun v5 v16 => c65568 h v5 v16),(fun v23 v37 => c137447342080 h v23 v37),(fun v43 v51 => c2260595906707456 h v43 v51),(fun v24 v38 => c274894684160 h v24 v38),(fun v42 v48 => c285873023221760 h v42 v48),(fun v2 v17 => c131084 h v2 v3 v17),(fun v29 v39 => c550292684808 h v3 v29 v39),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t1 (v3 : p 0 4) : False:=by
  by_cases v22:p 2 6
  · exact t2 h v3 v22
  · exact t3 h v3 v22
end A5.Pen.P11

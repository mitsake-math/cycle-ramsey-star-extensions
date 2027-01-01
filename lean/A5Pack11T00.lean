import A5Pack11C02
namespace A5.Pen.P11
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 11 p)
include h
def b24 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,7),.absent (0,9),.absent (1,3),.absent (1,8),.absent (1,10),.absent (2,4),.absent (2,7),.absent (2,9),.absent (3,5),.absent (3,7),.absent (3,8),.absent (3,10),.absent (4,6),.absent (4,8),.absent (4,9),.absent (5,7),.absent (6,8),.absent (7,9),.absent (8,10),.excl (0,3) (1,5),.excl (1,4) (2,6),.excl (1,6) (2,8),.excl (3,9) (5,10),.excl (0,8) (6,10),.excl (5,9) (7,10),.excl (0,5) (1,7),.excl (0,6) (4,10),.one (0,1),.one (0,10),.one (1,2),.one (1,9),.one (2,3),.one (2,5),.one (2,10),.one (3,4),.one (3,6),.one (4,5),.one (4,7),.one (5,6),.one (5,8),.one (6,7),.one (6,9),.one (7,8),.one (8,9),.one (9,10)]
theorem t24 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) (v33 : ¬ p 3 10) (v37 : ¬ p 4 8) (v16 : ¬ p 1 8) (v31 : ¬ p 3 8) (v25 : ¬ p 2 9) (v23 : ¬ p 2 7) (v38 : ¬ p 4 9) : False:=by
  apply Pack.contradiction h b24
  · exact ⟨(fun v1 => c2 h v1),v3,v6,(fun v8 => c256 h v8),(fun v11 => c2048 h v11),v16,(fun v18 => c262144 h v18),(fun v20 => c1048576 h v20),v23,v25,(fun v28 => c268435456 h v28),v30,v31,v33,(fun v35 => c34359738368 h v35),v37,v38,(fun v41 => c2199023255552 h v41),(fun v46 => c70368744177664 h v46),(fun v50 => c1125899906842624 h v50),(fun v53 => c9007199254740992 h v53),(fun v2 v13 => c8196 h v2 v13),(fun v12 v22 => c4198400 h v12 v22),(fun v14 v24 => c16793600 h v14 v24),(fun v32 v44 => c17596481011712 h v32 v44),(fun v7 v48 => c281474976710784 h v7 v48),(fun v43 v51 => c2260595906707456 h v43 v51),(fun v4 v15 => c32784 h v4 v15),(fun v5 v39 => c549755813920 h v5 v39),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
def b23 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,7),.absent (0,9),.absent (1,3),.absent (1,8),.absent (1,10),.absent (2,4),.absent (2,7),.absent (2,8),.absent (2,9),.absent (3,5),.absent (3,7),.absent (3,8),.absent (3,10),.absent (4,6),.absent (4,8),.absent (5,7),.absent (6,8),.absent (6,10),.absent (7,9),.absent (8,10),.excl (1,4) (2,6),.excl (1,5) (3,6),.excl (0,6) (4,10),.excl (4,7) (5,9),.excl (0,3) (1,7),.excl (0,8) (2,10),.excl (1,6) (5,10),.excl (3,9) (7,10),.one (0,1),.one (0,10),.one (1,2),.one (1,9),.one (2,3),.one (2,5),.one (3,4),.one (4,5),.one (4,9),.one (5,6),.one (5,8),.one (6,7),.one (6,9),.one (7,8),.one (8,9),.one (9,10)]
theorem t23 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) (v33 : ¬ p 3 10) (v37 : ¬ p 4 8) (v16 : ¬ p 1 8) (v31 : ¬ p 3 8) (v25 : ¬ p 2 9) (v23 : ¬ p 2 7) (v38 : p 4 9) : False:=by
  apply Pack.contradiction h b23
  · exact ⟨(fun v1 => c2 h v1),v3,(fun v4 => c274877906960 h v4 v38),v6,(fun v8 => c256 h v8),(fun v11 => c2048 h v11),v16,(fun v18 => c262144 h v18),(fun v20 => c1048576 h v20),v23,(fun v24 => c274894684160 h v24 v38),v25,(fun v28 => c268435456 h v28),v30,v31,v33,(fun v35 => c34359738368 h v35),v37,(fun v41 => c2199023255552 h v41),(fun v46 => c70368744177664 h v46),(fun v48 => c281749854617600 h v38 v48),(fun v50 => c1125899906842624 h v50),(fun v53 => c9007199254740992 h v53),(fun v12 v22 => c4198400 h v12 v22),(fun v13 v29 => c536879104 h v13 v29),(fun v5 v39 => c549755813920 h v5 v39),(fun v36 v43 => c8864812498944 h v36 v43),(fun v2 v15 => c274877939716 h v2 v15 v38),(fun v7 v26 => c274945015936 h v7 v26 v38),(fun v14 v44 => c17592186060800 h v14 v44),(fun v32 v51 => c2252078986559488 h v32 v38 v51),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t22 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) (v33 : ¬ p 3 10) (v37 : ¬ p 4 8) (v16 : ¬ p 1 8) (v31 : ¬ p 3 8) (v25 : ¬ p 2 9) (v23 : ¬ p 2 7) : False:=by
  by_cases v38:p 4 9
  · exact t23 h v3 v6 v30 v33 v37 v16 v31 v25 v23 v38
  · exact t24 h v3 v6 v30 v33 v37 v16 v31 v25 v23 v38
def b21 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,6),.absent (0,7),.absent (0,9),.absent (1,3),.absent (1,5),.absent (1,8),.absent (1,10),.absent (2,4),.absent (2,9),.absent (3,5),.absent (3,7),.absent (3,8),.absent (3,9),.absent (3,10),.absent (4,6),.absent (4,8),.absent (5,7),.absent (6,8),.absent (7,9),.absent (8,10),.excl (5,9) (7,10),.excl (2,6) (4,7),.excl (5,8) (6,10),.excl (0,3) (1,9),.excl (0,8) (4,10),.excl (0,5) (1,7),.excl (1,6) (2,8),.one (0,1),.one (0,10),.one (1,2),.one (1,4),.one (2,3),.one (2,5),.one (2,7),.one (2,10),.one (3,4),.one (3,6),.one (4,5),.one (4,9),.one (5,6),.one (5,10),.one (6,7),.one (6,9),.one (7,8),.one (8,9),.one (9,10)]
theorem t21 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) (v33 : ¬ p 3 10) (v37 : ¬ p 4 8) (v16 : ¬ p 1 8) (v31 : ¬ p 3 8) (v25 : ¬ p 2 9) (v23 : p 2 7) : False:=by
  apply Pack.contradiction h b21
  · exact ⟨(fun v1 => c2 h v1),v3,(fun v5 => c8388640 h v5 v23),v6,(fun v8 => c256 h v8),(fun v11 => c2048 h v11),(fun v13 => c8396800 h v13 v23),v16,(fun v18 => c262144 h v18),(fun v20 => c1048576 h v20),v25,(fun v28 => c268435456 h v28),v30,v31,(fun v32 => c4303355904 h v23 v32),v33,(fun v35 => c34359738368 h v35),v37,(fun v41 => c2199023255552 h v41),(fun v46 => c70368744177664 h v46),(fun v50 => c1125899906842624 h v50),(fun v53 => c9007199254740992 h v53),(fun v43 v51 => c2260595906707456 h v43 v51),(fun v22 v36 => c68723671040 h v22 v36),(fun v42 v48 => c285873023221760 h v42 v48),(fun v2 v17 => c8519684 h v2 v17 v23),(fun v7 v39 => c549764202624 h v7 v23 v39),(fun v4 v15 => c32784 h v4 v15),(fun v14 v24 => c16793600 h v14 v24),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t20 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) (v33 : ¬ p 3 10) (v37 : ¬ p 4 8) (v16 : ¬ p 1 8) (v31 : ¬ p 3 8) (v25 : ¬ p 2 9) : False:=by
  by_cases v23:p 2 7
  · exact t21 h v3 v6 v30 v33 v37 v16 v31 v25 v23
  · exact t22 h v3 v6 v30 v33 v37 v16 v31 v25 v23
def b19 : List Pack.Bin:=[.absent (0,2),.absent (0,3),.absent (0,4),.absent (0,7),.absent (0,8),.absent (0,9),.absent (1,3),.absent (1,7),.absent (1,8),.absent (1,10),.absent (2,4),.absent (3,5),.absent (3,7),.absent (3,8),.absent (3,10),.absent (4,6),.absent (4,8),.absent (4,10),.absent (5,7),.absent (6,8),.absent (7,9),.absent (8,10),.excl (1,4) (2,10),.excl (1,9) (7,10),.excl (1,5) (3,6),.excl (5,8) (6,10),.excl (0,5) (2,6),.excl (0,6) (2,7),.excl (1,6) (2,8),.excl (4,7) (5,9),.excl (3,9) (5,10),.one (0,1),.one (0,10),.one (1,2),.one (2,3),.one (2,5),.one (2,9),.one (3,4),.one (4,5),.one (4,9),.one (5,6),.one (6,7),.one (6,9),.one (7,8),.one (8,9),.one (9,10)]
theorem t19 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) (v33 : ¬ p 3 10) (v37 : ¬ p 4 8) (v16 : ¬ p 1 8) (v31 : ¬ p 3 8) (v25 : p 2 9) : False:=by
  apply Pack.contradiction h b19
  · exact ⟨(fun v1 => c2 h v1),(fun v2 => c33554436 h v2 v25),v3,v6,(fun v7 => c33554560 h v7 v25),(fun v8 => c256 h v8),(fun v11 => c2048 h v11),(fun v15 => c33587200 h v15 v25),v16,(fun v18 => c262144 h v18),(fun v20 => c1048576 h v20),(fun v28 => c268435456 h v28),v30,v31,v33,(fun v35 => c34359738368 h v35),v37,(fun v39 => c549789368320 h v25 v39),(fun v41 => c2199023255552 h v41),(fun v46 => c70368744177664 h v46),(fun v50 => c1125899906842624 h v50),(fun v53 => c9007199254740992 h v53),(fun v12 v26 => c100667392 h v12 v25 v26),(fun v17 v51 => c2251799847370752 h v17 v25 v51),(fun v13 v29 => c536879104 h v13 v29),(fun v42 v48 => c285873023221760 h v42 v48),(fun v4 v22 => c4194320 h v4 v22),(fun v5 v23 => c8388640 h v5 v23),(fun v14 v24 => c16793600 h v14 v24),(fun v36 v43 => c8864812498944 h v36 v43),(fun v32 v44 => c17596481011712 h v32 v44),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t18 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) (v33 : ¬ p 3 10) (v37 : ¬ p 4 8) (v16 : ¬ p 1 8) (v31 : ¬ p 3 8) : False:=by
  by_cases v25:p 2 9
  · exact t19 h v3 v6 v30 v33 v37 v16 v31 v25
  · exact t20 h v3 v6 v30 v33 v37 v16 v31 v25
def b17 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,7),.absent (0,9),.absent (1,3),.absent (1,7),.absent (1,8),.absent (1,10),.absent (2,4),.absent (2,6),.absent (3,5),.absent (3,7),.absent (3,10),.absent (4,6),.absent (4,8),.absent (4,10),.absent (5,7),.absent (5,9),.absent (6,8),.absent (7,9),.absent (8,10),.excl (1,5) (3,6),.excl (5,8) (6,10),.excl (1,6) (2,8),.excl (0,3) (2,9),.excl (3,9) (5,10),.excl (0,5) (1,9),.excl (0,6) (2,10),.excl (1,4) (7,10),.one (0,1),.one (0,8),.one (0,10),.one (1,2),.one (2,3),.one (2,5),.one (2,7),.one (3,4),.one (3,8),.one (4,5),.one (4,7),.one (4,9),.one (5,6),.one (6,7),.one (6,9),.one (7,8),.one (8,9),.one (9,10)]
theorem t17 (v3 : ¬ p 0 4) (v6 : ¬ p 0 7) (v30 : ¬ p 3 7) (v33 : ¬ p 3 10) (v37 : ¬ p 4 8) (v16 : ¬ p 1 8) (v31 : p 3 8) : False:=by
  apply Pack.contradiction h b17
  · exact ⟨(fun v1 => c2 h v1),v3,v6,(fun v8 => c256 h v8),(fun v11 => c2048 h v11),(fun v15 => c2147516416 h v15 v31),v16,(fun v18 => c262144 h v18),(fun v20 => c1048576 h v20),(fun v22 => c2151677952 h v22 v31),(fun v28 => c268435456 h v28),v30,v33,(fun v35 => c34359738368 h v35),v37,(fun v39 => c551903297536 h v31 v39),(fun v41 => c2199023255552 h v41),(fun v43 => c8798240505856 h v31 v43),(fun v46 => c70368744177664 h v46),(fun v50 => c1125899906842624 h v50),(fun v53 => c9007199254740992 h v53),(fun v13 v29 => c536879104 h v13 v29),(fun v42 v48 => c285873023221760 h v42 v48),(fun v14 v24 => c16793600 h v14 v24),(fun v2 v25 => c33554436 h v2 v25),(fun v32 v44 => c17596481011712 h v32 v44),(fun v4 v17 => c2147614736 h v4 v17 v31),(fun v5 v26 => c2214592544 h v5 v26 v31),(fun v12 v51 => c2251801961172992 h v12 v31 v51),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
end A5.Pen.P11

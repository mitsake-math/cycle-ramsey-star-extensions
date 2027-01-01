import A5Pack10T01
namespace A5.Pen.P10
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 10 p)
include h
theorem t6 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) : False:=by
  by_cases v20:p 2 6
  · exact t7 h v3 v5 v20
  · exact t8 h v3 v5 v20
def b5 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,8),.absent (1,3),.absent (1,8),.absent (1,9),.absent (2,4),.absent (2,7),.absent (3,5),.absent (4,6),.absent (4,9),.absent (5,7),.absent (5,8),.absent (6,8),.absent (7,9),.excl (0,3) (1,5),.excl (3,6) (4,8),.excl (0,7) (2,8),.excl (2,5) (3,7),.excl (1,7) (6,9),.excl (0,5) (2,6),.excl (1,4) (3,9),.excl (1,6) (5,9),.excl (2,9) (3,8),.one (0,1),.one (0,6),.one (0,9),.one (1,2),.one (2,3),.one (3,4),.one (4,5),.one (4,7),.one (5,6),.one (6,7),.one (7,8),.one (8,9)]
theorem t5 (v3 : ¬ p 0 4) (v5 : p 0 6) : False:=by
  apply Pack.contradiction h b5
  · exact ⟨(fun v1 => c2 h v1),v3,(fun v7 => c128 h v7),(fun v10 => c1024 h v10),(fun v15 => c32800 h v5 v15),(fun v16 => c65536 h v16),(fun v18 => c262144 h v18),(fun v21 => c2097184 h v5 v21),(fun v25 => c33554432 h v25),(fun v31 => c2147483648 h v31),(fun v34 => c17179869216 h v5 v34),(fun v36 => c68719476736 h v36),(fun v37 => c137438953504 h v5 v37),(fun v40 => c1099511627776 h v40),(fun v43 => c8796093022208 h v43),(fun v2 v12 => c4100 h v2 v12),(fun v26 v33 => c8657043456 h v26 v33),(fun v6 v22 => c4194368 h v6 v22),(fun v19 v27 => c134742016 h v19 v27),(fun v14 v41 => c2199023271936 h v14 v41),(fun v4 v20 => c1048592 h v4 v20),(fun v11 v29 => c536872960 h v11 v29),(fun v13 v38 => c274877915136 h v13 v38),(fun v23 v28 => c276824096 h v5 v23 v28),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t4 (v3 : ¬ p 0 4) : False:=by
  by_cases v5:p 0 6
  · exact t5 h v3 v5
  · exact t6 h v3 v5
def b3 : List Pack.Bin:=[.absent (0,2),.absent (0,8),.absent (1,3),.absent (1,6),.absent (1,9),.absent (2,4),.absent (2,5),.absent (2,6),.absent (2,9),.absent (3,5),.absent (3,8),.absent (4,6),.absent (5,7),.absent (6,8),.absent (7,9),.excl (4,7) (5,9),.excl (0,7) (2,8),.excl (1,4) (3,9),.excl (0,3) (1,5),.excl (0,5) (1,7),.excl (0,6) (1,8),.excl (2,7) (4,8),.excl (3,7) (5,8),.excl (3,6) (4,9),.one (0,1),.one (0,4),.one (0,9),.one (1,2),.one (2,3),.one (3,4),.one (4,5),.one (5,6),.one (6,7),.one (6,9),.one (7,8),.one (8,9)]
theorem t3 (v3 : p 0 4) (v20 : ¬ p 2 6) : False:=by
  apply Pack.contradiction h b3
  · exact ⟨(fun v1 => c2 h v1),(fun v7 => c128 h v7),(fun v10 => c1024 h v10),(fun v13 => c8200 h v3 v13),(fun v16 => c65536 h v16),(fun v18 => c262144 h v18),(fun v19 => c524296 h v3 v19),v20,(fun v23 => c8388616 h v3 v23),(fun v25 => c33554432 h v25),(fun v28 => c268435464 h v3 v28),(fun v31 => c2147483648 h v31),(fun v36 => c68719476736 h v36),(fun v40 => c1099511627776 h v40),(fun v43 => c8796093022208 h v43),(fun v32 v38 => c279172874240 h v32 v38),(fun v6 v22 => c4194368 h v6 v22),(fun v11 v29 => c536872960 h v11 v29),(fun v2 v12 => c4100 h v2 v12),(fun v4 v14 => c16400 h v4 v14),(fun v5 v15 => c32800 h v5 v15),(fun v21 v33 => c8592031744 h v21 v33),(fun v27 v37 => c137573171200 h v27 v37),(fun v26 v34 => c17246978056 h v3 v26 v34),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
def b2 : List Pack.Bin:=[.absent (0,2),.absent (0,5),.absent (0,8),.absent (1,3),.absent (1,4),.absent (1,5),.absent (1,6),.absent (1,7),.absent (1,9),.absent (2,4),.absent (2,5),.absent (2,9),.absent (3,5),.absent (3,7),.absent (3,8),.absent (3,9),.absent (4,6),.absent (4,7),.absent (5,7),.absent (5,9),.absent (6,8),.absent (7,9),.excl (0,3) (2,8),.excl (2,7) (4,8),.excl (0,7) (4,9),.excl (1,8) (6,9),.excl (0,6) (5,8),.one (0,1),.one (0,4),.one (0,9),.one (1,2),.one (2,3),.one (2,6),.one (3,4),.one (3,6),.one (4,5),.one (5,6),.one (6,7),.one (7,8),.one (8,9)]
theorem t2 (v3 : p 0 4) (v20 : p 2 6) : False:=by
  apply Pack.contradiction h b2
  · exact ⟨(fun v1 => c2 h v1),(fun v4 => c1048592 h v4 v20),(fun v7 => c128 h v7),(fun v10 => c1024 h v10),(fun v11 => c1050624 h v11 v20),(fun v12 => c1052680 h v3 v12 v20),(fun v13 => c8200 h v3 v13),(fun v14 => c1064968 h v3 v14 v20),(fun v16 => c65536 h v16),(fun v18 => c262144 h v18),(fun v19 => c524296 h v3 v19),(fun v23 => c8388616 h v3 v23),(fun v25 => c33554432 h v25),(fun v27 => c135266312 h v3 v20 v27),(fun v28 => c268435464 h v3 v28),(fun v29 => c537919496 h v3 v20 v29),(fun v31 => c2147483648 h v31),(fun v32 => c4296015872 h v20 v32),(fun v36 => c68719476736 h v36),(fun v38 => c274878955528 h v3 v20 v38),(fun v40 => c1099511627776 h v40),(fun v43 => c8796093022208 h v43),(fun v2 v22 => c4194308 h v2 v22),(fun v21 v33 => c8592031744 h v21 v33),(fun v6 v34 => c17180917824 h v6 v20 v34),(fun v15 v41 => c2199023288328 h v3 v15 v41),(fun v5 v37 => c137438953504 h v5 v37),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t1 (v3 : p 0 4) : False:=by
  by_cases v20:p 2 6
  · exact t2 h v3 v20
  · exact t3 h v3 v20
theorem t0  : False:=by
  by_cases v3:p 0 4
  · exact t1 h  v3
  · exact t4 h  v3
end A5.Pen.P10

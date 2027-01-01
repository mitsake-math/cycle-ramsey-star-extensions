import A5Pack9T00
namespace A5.Pen.P9
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 9 p)
include h
theorem t12 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) (v12 : ¬ p 1 6) (v18 : ¬ p 2 6) (v19 : ¬ p 2 7) : False:=by
  by_cases v24:p 3 7
  · exact t13 h v3 v4 v11 v12 v18 v19 v24
  · exact t14 h v3 v4 v11 v12 v18 v19 v24
def b11 : List Pack.Bin:=[.absent (0,2),.absent (0,3),.absent (0,4),.absent (0,5),.absent (0,6),.absent (0,7),.absent (1,3),.absent (1,5),.absent (1,6),.absent (1,8),.absent (2,4),.absent (2,6),.absent (3,5),.absent (4,6),.absent (4,8),.absent (5,7),.absent (6,8),.excl (2,5) (3,7),.excl (1,4) (2,8),.excl (1,7) (3,8),.one (0,1),.one (0,8),.one (1,2),.one (2,3),.one (2,7),.one (3,4),.one (3,6),.one (4,5),.one (4,7),.one (5,6),.one (5,8),.one (6,7),.one (7,8)]
theorem t11 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) (v12 : ¬ p 1 6) (v18 : ¬ p 2 6) (v19 : p 2 7) : False:=by
  apply Pack.contradiction h b11
  · exact ⟨(fun v1 => c2 h v1),(fun v2 => c524292 h v2 v19),v3,v4,(fun v5 => c524320 h v5 v19),(fun v6 => c64 h v6),(fun v9 => c512 h v9),v11,v12,(fun v14 => c16384 h v14),(fun v16 => c65536 h v16),v18,(fun v22 => c4194304 h v22),(fun v27 => c134217728 h v27),(fun v29 => c537395200 h v19 v29),(fun v31 => c2147483648 h v31),(fun v34 => c17179869184 h v34),(fun v17 v24 => c16908288 h v17 v24),(fun v10 v20 => c1573888 h v10 v19 v20),(fun v13 v25 => c33562624 h v13 v25),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t10 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) (v12 : ¬ p 1 6) (v18 : ¬ p 2 6) : False:=by
  by_cases v19:p 2 7
  · exact t11 h v3 v4 v11 v12 v18 v19
  · exact t12 h v3 v4 v11 v12 v18 v19
def b9 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,7),.absent (1,3),.absent (1,4),.absent (1,5),.absent (1,6),.absent (1,8),.absent (2,4),.absent (3,5),.absent (3,8),.absent (4,6),.absent (4,7),.absent (5,7),.absent (6,8),.excl (1,7) (4,8),.excl (0,6) (2,7),.excl (2,5) (3,7),.excl (3,6) (5,8),.one (0,1),.one (0,3),.one (0,8),.one (1,2),.one (2,3),.one (2,6),.one (2,8),.one (3,4),.one (4,5),.one (5,6),.one (6,7),.one (7,8)]
theorem t9 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) (v12 : ¬ p 1 6) (v18 : p 2 6) : False:=by
  apply Pack.contradiction h b9
  · exact ⟨(fun v1 => c2 h v1),v3,v4,(fun v6 => c64 h v6),(fun v9 => c512 h v9),(fun v10 => c263168 h v10 v18),v11,v12,(fun v14 => c16384 h v14),(fun v16 => c65536 h v16),(fun v22 => c4194304 h v22),(fun v25 => c33816576 h v18 v25),(fun v27 => c134217728 h v27),(fun v28 => c268697600 h v18 v28),(fun v31 => c2147483648 h v31),(fun v34 => c17179869184 h v34),(fun v13 v29 => c537141248 h v13 v18 v29),(fun v5 v19 => c524320 h v5 v19),(fun v17 v24 => c16908288 h v17 v24),(fun v23 v32 => c4303618048 h v18 v23 v32),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t8 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) (v12 : ¬ p 1 6) : False:=by
  by_cases v18:p 2 6
  · exact t9 h v3 v4 v11 v12 v18
  · exact t10 h v3 v4 v11 v12 v18
def b7 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,7),.absent (1,3),.absent (1,5),.absent (1,8),.absent (2,4),.absent (2,8),.absent (3,5),.absent (3,7),.absent (4,6),.absent (5,7),.absent (5,8),.absent (6,8),.excl (3,6) (4,8),.excl (1,4) (2,6),.excl (1,7) (3,8),.excl (0,3) (2,7),.excl (0,6) (4,7),.one (0,1),.one (0,8),.one (1,2),.one (1,6),.one (2,3),.one (2,5),.one (3,4),.one (4,5),.one (5,6),.one (6,7),.one (7,8)]
theorem t7 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) (v12 : p 1 6) : False:=by
  apply Pack.contradiction h b7
  · exact ⟨(fun v1 => c2 h v1),v3,v4,(fun v6 => c64 h v6),(fun v9 => c512 h v9),v11,(fun v14 => c16384 h v14),(fun v16 => c65536 h v16),(fun v20 => c1052672 h v12 v20),(fun v22 => c4194304 h v22),(fun v24 => c16781312 h v12 v24),(fun v27 => c134217728 h v27),(fun v31 => c2147483648 h v31),(fun v32 => c4294971392 h v12 v32),(fun v34 => c17179869184 h v34),(fun v23 v29 => c545259520 h v23 v29),(fun v10 v18 => c263168 h v10 v18),(fun v13 v25 => c33562624 h v13 v25),(fun v2 v19 => c524292 h v2 v19),(fun v5 v28 => c268439584 h v5 v12 v28),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t6 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) : False:=by
  by_cases v12:p 1 6
  · exact t7 h v3 v4 v11 v12
  · exact t8 h v3 v4 v11 v12
def b5 : List Pack.Bin:=[.absent (0,2),.absent (0,3),.absent (0,4),.absent (0,5),.absent (0,7),.absent (1,3),.absent (1,8),.absent (2,4),.absent (2,7),.absent (3,5),.absent (3,6),.absent (4,6),.absent (4,8),.absent (5,7),.absent (6,8),.excl (1,7) (3,8),.excl (2,5) (3,7),.excl (1,6) (5,8),.excl (1,4) (2,6),.one (0,1),.one (0,6),.one (0,8),.one (1,2),.one (1,5),.one (2,3),.one (2,8),.one (3,4),.one (4,5),.one (4,7),.one (5,6),.one (6,7),.one (7,8)]
theorem t5 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : p 1 5) : False:=by
  apply Pack.contradiction h b5
  · exact ⟨(fun v1 => c2 h v1),(fun v2 => c2052 h v2 v11),v3,v4,(fun v6 => c64 h v6),(fun v9 => c512 h v9),(fun v14 => c16384 h v14),(fun v16 => c65536 h v16),(fun v19 => c526336 h v11 v19),(fun v22 => c4194304 h v22),(fun v23 => c8390656 h v11 v23),(fun v27 => c134217728 h v27),(fun v29 => c536872960 h v11 v29),(fun v31 => c2147483648 h v31),(fun v34 => c17179869184 h v34),(fun v13 v25 => c33562624 h v13 v25),(fun v17 v24 => c16908288 h v17 v24),(fun v12 v32 => c4294971392 h v12 v32),(fun v10 v18 => c263168 h v10 v18),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
end A5.Pen.P9

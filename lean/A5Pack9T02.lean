import A5Pack9T01
namespace A5.Pen.P9
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 9 p)
include h
theorem t4 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) : False:=by
  by_cases v11:p 1 5
  · exact t5 h v3 v4 v11
  · exact t6 h v3 v4 v11
def b3 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,7),.absent (1,3),.absent (1,7),.absent (1,8),.absent (2,4),.absent (2,6),.absent (3,5),.absent (3,8),.absent (4,6),.absent (4,7),.absent (5,7),.absent (6,8),.excl (2,5) (3,7),.excl (0,3) (1,5),.excl (1,4) (2,7),.excl (1,6) (2,8),.excl (0,6) (4,8),.excl (3,6) (5,8),.one (0,1),.one (0,5),.one (0,8),.one (1,2),.one (2,3),.one (3,4),.one (4,5),.one (5,6),.one (6,7),.one (7,8)]
theorem t3 (v3 : ¬ p 0 4) (v4 : p 0 5) : False:=by
  apply Pack.contradiction h b3
  · exact ⟨(fun v1 => c2 h v1),v3,(fun v6 => c64 h v6),(fun v9 => c512 h v9),(fun v13 => c8208 h v4 v13),(fun v14 => c16384 h v14),(fun v16 => c65536 h v16),(fun v18 => c262160 h v4 v18),(fun v22 => c4194304 h v22),(fun v25 => c33554448 h v4 v25),(fun v27 => c134217728 h v27),(fun v28 => c268435472 h v4 v28),(fun v31 => c2147483648 h v31),(fun v34 => c17179869184 h v34),(fun v17 v24 => c16908288 h v17 v24),(fun v2 v11 => c2052 h v2 v11),(fun v10 v19 => c525328 h v4 v10 v19),(fun v12 v20 => c1052672 h v12 v20),(fun v5 v29 => c536870944 h v5 v29),(fun v23 v32 => c4303355920 h v4 v23 v32),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t2 (v3 : ¬ p 0 4) : False:=by
  by_cases v4:p 0 5
  · exact t3 h v3 v4
  · exact t4 h v3 v4
def b1 : List Pack.Bin:=[.absent (0,2),.absent (0,7),.absent (1,3),.absent (1,6),.absent (1,8),.absent (2,4),.absent (2,5),.absent (2,8),.absent (3,5),.absent (3,7),.absent (4,6),.absent (5,7),.absent (6,8),.excl (0,6) (2,7),.excl (0,5) (4,7),.excl (2,6) (5,8),.excl (0,3) (1,5),.excl (1,4) (3,8),.excl (3,6) (4,8),.one (0,1),.one (0,4),.one (0,8),.one (1,2),.one (1,7),.one (2,3),.one (3,4),.one (4,5),.one (5,6),.one (6,7),.one (7,8)]
theorem t1 (v3 : p 0 4) : False:=by
  apply Pack.contradiction h b1
  · exact ⟨(fun v1 => c2 h v1),(fun v6 => c64 h v6),(fun v9 => c512 h v9),(fun v12 => c4104 h v3 v12),(fun v14 => c16384 h v14),(fun v16 => c65536 h v16),(fun v17 => c131080 h v3 v17),(fun v20 => c1048584 h v3 v20),(fun v22 => c4194304 h v22),(fun v24 => c16777224 h v3 v24),(fun v27 => c134217728 h v27),(fun v31 => c2147483648 h v31),(fun v34 => c17179869184 h v34),(fun v5 v19 => c524320 h v5 v19),(fun v4 v28 => c268435472 h v4 v28),(fun v18 v32 => c4295229448 h v3 v18 v32),(fun v2 v11 => c2052 h v2 v11),(fun v10 v25 => c33555456 h v10 v25),(fun v23 v29 => c545259520 h v23 v29),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t0  : False:=by
  by_cases v3:p 0 4
  · exact t1 h  v3
  · exact t2 h  v3
end A5.Pen.P9

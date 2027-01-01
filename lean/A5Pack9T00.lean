import A5Pack9C01
namespace A5.Pen.P9
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 9 p)
include h
def b20 : List Pack.Bin:=[.absent (0,2),.absent (0,3),.absent (0,4),.absent (0,5),.absent (0,7),.absent (1,3),.absent (1,5),.absent (1,6),.absent (1,8),.absent (2,4),.absent (2,6),.absent (2,7),.absent (3,5),.absent (3,7),.absent (3,8),.absent (4,6),.absent (4,8),.absent (5,7),.absent (6,8),.one (0,1),.one (0,6),.one (0,8),.one (1,2),.one (1,4),.one (1,7),.one (2,3),.one (2,5),.one (2,8),.one (3,4),.one (3,6),.one (4,5),.one (4,7),.one (5,6),.one (5,8),.one (6,7),.one (7,8)]
theorem t20 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) (v12 : ¬ p 1 6) (v18 : ¬ p 2 6) (v19 : ¬ p 2 7) (v24 : ¬ p 3 7) (v25 : ¬ p 3 8) (v29 : ¬ p 4 8) (v2 : ¬ p 0 3) : False:=by
  apply Pack.contradiction h b20
  · exact ⟨(fun v1 => c2 h v1),v2,v3,v4,(fun v6 => c64 h v6),(fun v9 => c512 h v9),v11,v12,(fun v14 => c16384 h v14),(fun v16 => c65536 h v16),v18,v19,(fun v22 => c4194304 h v22),v24,v25,(fun v27 => c134217728 h v27),v29,(fun v31 => c2147483648 h v31),(fun v34 => c17179869184 h v34),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
def b19 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,7),.absent (1,3),.absent (1,5),.absent (1,6),.absent (1,8),.absent (2,4),.absent (2,6),.absent (2,7),.absent (3,5),.absent (3,7),.absent (3,8),.absent (4,6),.absent (4,8),.absent (5,7),.absent (6,8),.excl (2,5) (4,7),.excl (1,7) (5,8),.one (0,1),.one (0,3),.one (0,6),.one (0,8),.one (1,2),.one (1,4),.one (2,3),.one (2,8),.one (3,4),.one (3,6),.one (4,5),.one (5,6),.one (6,7),.one (7,8)]
theorem t19 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) (v12 : ¬ p 1 6) (v18 : ¬ p 2 6) (v19 : ¬ p 2 7) (v24 : ¬ p 3 7) (v25 : ¬ p 3 8) (v29 : ¬ p 4 8) (v2 : p 0 3) : False:=by
  apply Pack.contradiction h b19
  · exact ⟨(fun v1 => c2 h v1),v3,v4,(fun v6 => c64 h v6),(fun v9 => c512 h v9),v11,v12,(fun v14 => c16384 h v14),(fun v16 => c65536 h v16),v18,v19,(fun v22 => c4194304 h v22),v24,v25,(fun v27 => c134217728 h v27),v29,(fun v31 => c2147483648 h v31),(fun v34 => c17179869184 h v34),(fun v17 v28 => c268566532 h v2 v17 v28),(fun v13 v32 => c4294975492 h v2 v13 v32),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t18 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) (v12 : ¬ p 1 6) (v18 : ¬ p 2 6) (v19 : ¬ p 2 7) (v24 : ¬ p 3 7) (v25 : ¬ p 3 8) (v29 : ¬ p 4 8) : False:=by
  by_cases v2:p 0 3
  · exact t19 h v3 v4 v11 v12 v18 v19 v24 v25 v29 v2
  · exact t20 h v3 v4 v11 v12 v18 v19 v24 v25 v29 v2
def b17 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,6),.absent (0,7),.absent (1,3),.absent (1,5),.absent (1,6),.absent (1,8),.absent (2,4),.absent (2,6),.absent (2,7),.absent (3,5),.absent (3,6),.absent (3,7),.absent (3,8),.absent (4,6),.absent (5,7),.absent (6,8),.excl (2,5) (4,7),.excl (1,7) (5,8),.one (0,1),.one (0,3),.one (0,8),.one (1,2),.one (1,4),.one (2,3),.one (2,8),.one (3,4),.one (4,5),.one (4,8),.one (5,6),.one (6,7),.one (7,8)]
theorem t17 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) (v12 : ¬ p 1 6) (v18 : ¬ p 2 6) (v19 : ¬ p 2 7) (v24 : ¬ p 3 7) (v25 : ¬ p 3 8) (v29 : p 4 8) : False:=by
  apply Pack.contradiction h b17
  · exact ⟨(fun v1 => c2 h v1),v3,v4,(fun v5 => c536870944 h v5 v29),(fun v6 => c64 h v6),(fun v9 => c512 h v9),v11,v12,(fun v14 => c16384 h v14),(fun v16 => c65536 h v16),v18,v19,(fun v22 => c4194304 h v22),(fun v23 => c545259520 h v23 v29),v24,v25,(fun v27 => c134217728 h v27),(fun v31 => c2147483648 h v31),(fun v34 => c17179869184 h v34),(fun v17 v28 => c805437440 h v17 v28 v29),(fun v13 v32 => c4831846400 h v13 v29 v32),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t16 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) (v12 : ¬ p 1 6) (v18 : ¬ p 2 6) (v19 : ¬ p 2 7) (v24 : ¬ p 3 7) (v25 : ¬ p 3 8) : False:=by
  by_cases v29:p 4 8
  · exact t17 h v3 v4 v11 v12 v18 v19 v24 v25 v29
  · exact t18 h v3 v4 v11 v12 v18 v19 v24 v25 v29
def b15 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,7),.absent (1,3),.absent (1,4),.absent (1,5),.absent (1,6),.absent (1,7),.absent (1,8),.absent (2,4),.absent (2,6),.absent (2,7),.absent (3,5),.absent (3,7),.absent (4,6),.absent (5,7),.absent (6,8),.excl (3,6) (4,8),.excl (0,3) (2,5),.excl (0,6) (2,8),.one (0,1),.one (0,8),.one (1,2),.one (2,3),.one (3,4),.one (3,8),.one (4,5),.one (4,7),.one (5,6),.one (5,8),.one (6,7),.one (7,8)]
theorem t15 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) (v12 : ¬ p 1 6) (v18 : ¬ p 2 6) (v19 : ¬ p 2 7) (v24 : ¬ p 3 7) (v25 : p 3 8) : False:=by
  apply Pack.contradiction h b15
  · exact ⟨(fun v1 => c2 h v1),v3,v4,(fun v6 => c64 h v6),(fun v9 => c512 h v9),(fun v10 => c33555456 h v10 v25),v11,v12,(fun v13 => c33562624 h v13 v25),(fun v14 => c16384 h v14),(fun v16 => c65536 h v16),v18,v19,(fun v22 => c4194304 h v22),v24,(fun v27 => c134217728 h v27),(fun v31 => c2147483648 h v31),(fun v34 => c17179869184 h v34),(fun v23 v29 => c545259520 h v23 v29),(fun v2 v17 => c33685508 h v2 v17 v25),(fun v5 v20 => c34603040 h v5 v20 v25),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t14 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) (v12 : ¬ p 1 6) (v18 : ¬ p 2 6) (v19 : ¬ p 2 7) (v24 : ¬ p 3 7) : False:=by
  by_cases v25:p 3 8
  · exact t15 h v3 v4 v11 v12 v18 v19 v24 v25
  · exact t16 h v3 v4 v11 v12 v18 v19 v24 v25
def b13 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,7),.absent (1,3),.absent (1,5),.absent (1,6),.absent (1,8),.absent (2,4),.absent (2,5),.absent (2,6),.absent (2,7),.absent (3,5),.absent (4,6),.absent (5,7),.absent (5,8),.absent (6,8),.excl (1,7) (3,8),.excl (0,6) (4,7),.excl (3,6) (4,8),.one (0,1),.one (0,3),.one (0,8),.one (1,2),.one (1,4),.one (2,3),.one (2,8),.one (3,4),.one (3,7),.one (4,5),.one (5,6),.one (6,7),.one (7,8)]
theorem t13 (v3 : ¬ p 0 4) (v4 : ¬ p 0 5) (v11 : ¬ p 1 5) (v12 : ¬ p 1 6) (v18 : ¬ p 2 6) (v19 : ¬ p 2 7) (v24 : p 3 7) : False:=by
  apply Pack.contradiction h b13
  · exact ⟨(fun v1 => c2 h v1),v3,v4,(fun v6 => c64 h v6),(fun v9 => c512 h v9),v11,v12,(fun v14 => c16384 h v14),(fun v16 => c65536 h v16),(fun v17 => c16908288 h v17 v24),v18,v19,(fun v22 => c4194304 h v22),(fun v27 => c134217728 h v27),(fun v31 => c2147483648 h v31),(fun v32 => c4311744512 h v24 v32),(fun v34 => c17179869184 h v34),(fun v13 v25 => c33562624 h v13 v25),(fun v5 v28 => c285212704 h v5 v24 v28),(fun v23 v29 => c545259520 h v23 v29),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
end A5.Pen.P9

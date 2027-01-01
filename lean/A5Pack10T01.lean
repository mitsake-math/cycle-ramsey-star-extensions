import A5Pack10T00
namespace A5.Pen.P10
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 10 p)
include h
theorem t14 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) (v22 : ¬ p 2 8) (v33 : ¬ p 4 8) (v12 : ¬ p 1 5) : False:=by
  by_cases v14:p 1 7
  · exact t15 h v3 v5 v20 v22 v33 v12 v14
  · exact t16 h v3 v5 v20 v22 v33 v12 v14
def b13 : List Pack.Bin:=[.absent (0,2),.absent (0,3),.absent (0,4),.absent (0,6),.absent (0,8),.absent (1,3),.absent (1,9),.absent (2,4),.absent (2,6),.absent (2,7),.absent (2,8),.absent (3,5),.absent (3,6),.absent (4,6),.absent (4,8),.absent (4,9),.absent (5,7),.absent (6,8),.absent (7,9),.excl (1,8) (3,9),.excl (3,7) (5,8),.excl (1,4) (2,9),.excl (2,5) (4,7),.excl (0,5) (1,7),.excl (0,7) (5,9),.excl (3,8) (6,9),.one (0,1),.one (0,9),.one (1,2),.one (1,5),.one (1,6),.one (2,3),.one (3,4),.one (4,5),.one (5,6),.one (6,7),.one (7,8),.one (8,9)]
theorem t13 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) (v22 : ¬ p 2 8) (v33 : ¬ p 4 8) (v12 : p 1 5) : False:=by
  apply Pack.contradiction h b13
  · exact ⟨(fun v1 => c2 h v1),(fun v2 => c4100 h v2 v12),v3,v5,(fun v7 => c128 h v7),(fun v10 => c1024 h v10),(fun v16 => c65536 h v16),(fun v18 => c262144 h v18),v20,(fun v21 => c2101248 h v12 v21),v22,(fun v25 => c33554432 h v25),(fun v26 => c67112960 h v12 v26),(fun v31 => c2147483648 h v31),v33,(fun v34 => c17179873280 h v12 v34),(fun v36 => c68719476736 h v36),(fun v40 => c1099511627776 h v40),(fun v43 => c8796093022208 h v43),(fun v15 v29 => c536903680 h v15 v29),(fun v27 v37 => c137573171200 h v27 v37),(fun v11 v23 => c8394752 h v11 v12 v23),(fun v19 v32 => c4295495680 h v12 v19 v32),(fun v4 v14 => c16400 h v4 v14),(fun v6 v38 => c274877907008 h v6 v38),(fun v28 v41 => c2199291695104 h v12 v28 v41),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t12 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) (v22 : ¬ p 2 8) (v33 : ¬ p 4 8) : False:=by
  by_cases v12:p 1 5
  · exact t13 h v3 v5 v20 v22 v33 v12
  · exact t14 h v3 v5 v20 v22 v33 v12
def b11 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,6),.absent (0,8),.absent (1,3),.absent (1,9),.absent (2,4),.absent (2,6),.absent (2,7),.absent (2,8),.absent (3,5),.absent (3,6),.absent (4,6),.absent (5,7),.absent (6,8),.absent (6,9),.absent (7,9),.excl (1,4) (3,9),.excl (3,7) (5,8),.excl (4,7) (5,9),.excl (0,3) (1,5),.excl (1,7) (2,9),.excl (0,7) (3,8),.excl (2,5) (4,9),.one (0,1),.one (0,9),.one (1,2),.one (1,6),.one (1,8),.one (2,3),.one (3,4),.one (4,5),.one (4,8),.one (5,6),.one (6,7),.one (7,8),.one (8,9)]
theorem t11 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) (v22 : ¬ p 2 8) (v33 : p 4 8) : False:=by
  apply Pack.contradiction h b11
  · exact ⟨(fun v1 => c2 h v1),v3,(fun v4 => c8589934608 h v4 v33),v5,(fun v7 => c128 h v7),(fun v10 => c1024 h v10),(fun v16 => c65536 h v16),(fun v18 => c262144 h v18),v20,(fun v21 => c8592031744 h v21 v33),v22,(fun v25 => c33554432 h v25),(fun v26 => c8657043456 h v26 v33),(fun v31 => c2147483648 h v31),(fun v36 => c68719476736 h v36),(fun v40 => c1099511627776 h v40),(fun v41 => c2207613190144 h v33 v41),(fun v43 => c8796093022208 h v43),(fun v11 v29 => c536872960 h v11 v29),(fun v27 v37 => c137573171200 h v27 v37),(fun v32 v38 => c279172874240 h v32 v38),(fun v2 v12 => c4100 h v2 v12),(fun v14 v23 => c8404992 h v14 v23),(fun v6 v28 => c8858370112 h v6 v28 v33),(fun v19 v34 => c25770328064 h v19 v33 v34),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t10 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) (v22 : ¬ p 2 8) : False:=by
  by_cases v33:p 4 8
  · exact t11 h v3 v5 v20 v22 v33
  · exact t12 h v3 v5 v20 v22 v33
def b9 : List Pack.Bin:=[.absent (0,2),.absent (0,3),.absent (0,4),.absent (0,6),.absent (0,7),.absent (0,8),.absent (1,3),.absent (1,6),.absent (1,9),.absent (2,4),.absent (2,6),.absent (3,5),.absent (4,6),.absent (4,9),.absent (5,7),.absent (6,8),.absent (7,9),.excl (2,5) (3,7),.excl (1,7) (2,9),.excl (1,8) (3,9),.excl (3,8) (5,9),.excl (0,5) (4,7),.excl (1,5) (2,7),.excl (3,6) (4,8),.excl (1,4) (6,9),.one (0,1),.one (0,9),.one (1,2),.one (2,3),.one (2,8),.one (3,4),.one (4,5),.one (5,6),.one (5,8),.one (6,7),.one (7,8),.one (8,9)]
theorem t9 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) (v22 : p 2 8) : False:=by
  apply Pack.contradiction h b9
  · exact ⟨(fun v1 => c2 h v1),(fun v2 => c4194308 h v2 v22),v3,v5,(fun v6 => c4194368 h v6 v22),(fun v7 => c128 h v7),(fun v10 => c1024 h v10),(fun v13 => c4202496 h v13 v22),(fun v16 => c65536 h v16),(fun v18 => c262144 h v18),v20,(fun v25 => c33554432 h v25),(fun v31 => c2147483648 h v31),(fun v34 => c17184063488 h v22 v34),(fun v36 => c68719476736 h v36),(fun v40 => c1099511627776 h v40),(fun v43 => c8796093022208 h v43),(fun v19 v27 => c134742016 h v19 v27),(fun v14 v23 => c8404992 h v14 v23),(fun v15 v29 => c536903680 h v15 v29),(fun v28 v38 => c275146342400 h v28 v38),(fun v4 v32 => c4299161616 h v4 v22 v32),(fun v12 v21 => c2101248 h v12 v21),(fun v26 v33 => c8657043456 h v26 v33),(fun v11 v41 => c2199027451904 h v11 v22 v41),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t8 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) : False:=by
  by_cases v22:p 2 8
  · exact t9 h v3 v5 v20 v22
  · exact t10 h v3 v5 v20 v22
def b7 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,6),.absent (0,8),.absent (1,3),.absent (1,4),.absent (1,9),.absent (2,4),.absent (3,5),.absent (3,8),.absent (4,6),.absent (4,7),.absent (5,7),.absent (6,8),.absent (7,9),.excl (1,7) (2,9),.excl (2,5) (3,7),.excl (4,8) (6,9),.excl (1,5) (3,6),.excl (1,8) (3,9),.excl (0,3) (2,8),.excl (0,7) (5,9),.excl (1,6) (5,8),.one (0,1),.one (0,9),.one (1,2),.one (2,3),.one (2,6),.one (2,7),.one (3,4),.one (4,5),.one (4,9),.one (5,6),.one (6,7),.one (7,8),.one (8,9)]
theorem t7 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : p 2 6) : False:=by
  apply Pack.contradiction h b7
  · exact ⟨(fun v1 => c2 h v1),v3,(fun v4 => c1048592 h v4 v20),v5,(fun v7 => c128 h v7),(fun v10 => c1024 h v10),(fun v11 => c1050624 h v11 v20),(fun v16 => c65536 h v16),(fun v18 => c262144 h v18),(fun v25 => c33554432 h v25),(fun v28 => c269484032 h v20 v28),(fun v31 => c2147483648 h v31),(fun v32 => c4296015872 h v20 v32),(fun v36 => c68719476736 h v36),(fun v40 => c1099511627776 h v40),(fun v43 => c8796093022208 h v43),(fun v14 v23 => c8404992 h v14 v23),(fun v19 v27 => c134742016 h v19 v27),(fun v33 v41 => c2207613190144 h v33 v41),(fun v12 v26 => c67112960 h v12 v26),(fun v15 v29 => c536903680 h v15 v29),(fun v2 v22 => c4194308 h v2 v22),(fun v6 v38 => c274877907008 h v6 v38),(fun v13 v37 => c137440010240 h v13 v20 v37),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
end A5.Pen.P10

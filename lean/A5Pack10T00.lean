import A5Pack10C02
namespace A5.Pen.P10
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 10 p)
include h
theorem t22 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) (v22 : ¬ p 2 8) (v33 : ¬ p 4 8) (v12 : ¬ p 1 5) (v14 : ¬ p 1 7) (v27 : ¬ p 3 7) (v29 : ¬ p 3 9) (v38 : ¬ p 5 9) : False:=by
  obtain ⟨i,j,ij,jn,par,g⟩:=h.parity
  have cover:∀i j:Fin 10,i.val<j.val → i.val%2=j.val%2 → (i.val,j.val)∈([(0,2),(0,4),(0,6),(0,8),(1,3),(1,5),(1,7),(1,9),(2,4),(2,6),(2,8),(3,5),(3,7),(3,9),(4,6),(4,8),(5,7),(5,9),(6,8),(7,9)] : List (Nat×Nat)):=by decide
  have which:=cover ⟨i,by omega⟩ ⟨j,jn⟩ ij par
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at which
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (fun v1 => c2 h v1) g
  · exact v3 g
  · exact v5 g
  · exact (fun v7 => c128 h v7) g
  · exact (fun v10 => c1024 h v10) g
  · exact v12 g
  · exact v14 g
  · exact (fun v16 => c65536 h v16) g
  · exact (fun v18 => c262144 h v18) g
  · exact v20 g
  · exact v22 g
  · exact (fun v25 => c33554432 h v25) g
  · exact v27 g
  · exact v29 g
  · exact (fun v31 => c2147483648 h v31) g
  · exact v33 g
  · exact (fun v36 => c68719476736 h v36) g
  · exact v38 g
  · exact (fun v40 => c1099511627776 h v40) g
  · exact (fun v43 => c8796093022208 h v43) g
def b21 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,6),.absent (0,7),.absent (0,8),.absent (1,3),.absent (1,5),.absent (1,6),.absent (1,7),.absent (1,9),.absent (2,4),.absent (2,6),.absent (2,8),.absent (3,5),.absent (3,7),.absent (3,8),.absent (3,9),.absent (4,6),.absent (4,7),.absent (4,8),.absent (5,7),.absent (6,8),.absent (7,9),.excl (0,5) (3,6),.excl (1,8) (4,9),.excl (0,3) (2,7),.one (0,1),.one (0,9),.one (1,2),.one (1,4),.one (2,3),.one (2,5),.one (2,9),.one (3,4),.one (4,5),.one (5,6),.one (5,8),.one (5,9),.one (6,7),.one (6,9),.one (7,8),.one (8,9)]
theorem t21 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) (v22 : ¬ p 2 8) (v33 : ¬ p 4 8) (v12 : ¬ p 1 5) (v14 : ¬ p 1 7) (v27 : ¬ p 3 7) (v29 : ¬ p 3 9) (v38 : p 5 9) : False:=by
  apply Pack.contradiction h b21
  · exact ⟨(fun v1 => c2 h v1),v3,v5,(fun v6 => c274877907008 h v6 v38),(fun v7 => c128 h v7),(fun v10 => c1024 h v10),v12,(fun v13 => c274877915136 h v13 v38),v14,(fun v16 => c65536 h v16),(fun v18 => c262144 h v18),v20,v22,(fun v25 => c33554432 h v25),v27,(fun v28 => c275146342400 h v28 v38),v29,(fun v31 => c2147483648 h v31),(fun v32 => c279172874240 h v32 v38),v33,(fun v36 => c68719476736 h v36),(fun v40 => c1099511627776 h v40),(fun v43 => c8796093022208 h v43),(fun v4 v26 => c274945015824 h v4 v26 v38),(fun v15 v34 => c292057808896 h v15 v34 v38),(fun v2 v21 => c274880004100 h v2 v21 v38),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t20 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) (v22 : ¬ p 2 8) (v33 : ¬ p 4 8) (v12 : ¬ p 1 5) (v14 : ¬ p 1 7) (v27 : ¬ p 3 7) (v29 : ¬ p 3 9) : False:=by
  by_cases v38:p 5 9
  · exact t21 h v3 v5 v20 v22 v33 v12 v14 v27 v29 v38
  · exact t22 h v3 v5 v20 v22 v33 v12 v14 v27 v29 v38
def b19 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,6),.absent (0,8),.absent (1,3),.absent (1,4),.absent (1,5),.absent (1,7),.absent (1,8),.absent (1,9),.absent (2,4),.absent (2,6),.absent (2,7),.absent (2,8),.absent (3,5),.absent (3,7),.absent (4,6),.absent (4,8),.absent (5,7),.absent (6,8),.absent (7,9),.excl (0,3) (2,5),.excl (0,7) (2,9),.excl (3,8) (5,9),.excl (1,6) (5,8),.one (0,1),.one (0,9),.one (1,2),.one (2,3),.one (3,4),.one (3,6),.one (3,9),.one (4,5),.one (4,7),.one (4,9),.one (5,6),.one (6,7),.one (6,9),.one (7,8),.one (8,9)]
theorem t19 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) (v22 : ¬ p 2 8) (v33 : ¬ p 4 8) (v12 : ¬ p 1 5) (v14 : ¬ p 1 7) (v27 : ¬ p 3 7) (v29 : p 3 9) : False:=by
  apply Pack.contradiction h b19
  · exact ⟨(fun v1 => c2 h v1),v3,(fun v4 => c536870928 h v4 v29),v5,(fun v7 => c128 h v7),(fun v10 => c1024 h v10),(fun v11 => c536872960 h v11 v29),v12,v14,(fun v15 => c536903680 h v15 v29),(fun v16 => c65536 h v16),(fun v18 => c262144 h v18),v20,(fun v21 => c538968064 h v21 v29),v22,(fun v25 => c33554432 h v25),v27,(fun v31 => c2147483648 h v31),v33,(fun v36 => c68719476736 h v36),(fun v40 => c1099511627776 h v40),(fun v43 => c8796093022208 h v43),(fun v2 v19 => c537395204 h v2 v19 v29),(fun v6 v23 => c545259584 h v6 v23 v29),(fun v28 v38 => c275146342400 h v28 v38),(fun v13 v37 => c137975832576 h v13 v29 v37),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t18 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) (v22 : ¬ p 2 8) (v33 : ¬ p 4 8) (v12 : ¬ p 1 5) (v14 : ¬ p 1 7) (v27 : ¬ p 3 7) : False:=by
  by_cases v29:p 3 9
  · exact t19 h v3 v5 v20 v22 v33 v12 v14 v27 v29
  · exact t20 h v3 v5 v20 v22 v33 v12 v14 v27 v29
def b17 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,6),.absent (0,8),.absent (1,3),.absent (1,5),.absent (1,6),.absent (1,7),.absent (1,9),.absent (2,4),.absent (2,5),.absent (2,6),.absent (2,8),.absent (3,5),.absent (4,6),.absent (4,8),.absent (4,9),.absent (5,7),.absent (5,8),.absent (6,8),.absent (7,9),.excl (0,7) (5,9),.excl (1,4) (3,6),.excl (2,7) (3,9),.excl (0,5) (2,9),.excl (4,7) (6,9),.one (0,1),.one (0,3),.one (0,9),.one (1,2),.one (1,8),.one (2,3),.one (3,4),.one (3,7),.one (3,8),.one (4,5),.one (5,6),.one (6,7),.one (7,8),.one (8,9)]
theorem t17 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) (v22 : ¬ p 2 8) (v33 : ¬ p 4 8) (v12 : ¬ p 1 5) (v14 : ¬ p 1 7) (v27 : p 3 7) : False:=by
  apply Pack.contradiction h b17
  · exact ⟨(fun v1 => c2 h v1),v3,v5,(fun v7 => c128 h v7),(fun v10 => c1024 h v10),v12,(fun v13 => c134225920 h v13 v27),v14,(fun v16 => c65536 h v16),(fun v18 => c262144 h v18),(fun v19 => c134742016 h v19 v27),v20,v22,(fun v25 => c33554432 h v25),(fun v31 => c2147483648 h v31),v33,(fun v34 => c17314086912 h v27 v34),(fun v36 => c68719476736 h v36),(fun v37 => c137573171200 h v27 v37),(fun v40 => c1099511627776 h v40),(fun v43 => c8796093022208 h v43),(fun v6 v38 => c274877907008 h v6 v38),(fun v11 v26 => c201328640 h v11 v26 v27),(fun v21 v29 => c538968064 h v21 v29),(fun v4 v23 => c142606352 h v4 v23 v27),(fun v32 v41 => c2203452440576 h v27 v32 v41),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t16 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) (v22 : ¬ p 2 8) (v33 : ¬ p 4 8) (v12 : ¬ p 1 5) (v14 : ¬ p 1 7) : False:=by
  by_cases v27:p 3 7
  · exact t17 h v3 v5 v20 v22 v33 v12 v14 v27
  · exact t18 h v3 v5 v20 v22 v33 v12 v14 v27
def b15 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,6),.absent (0,8),.absent (1,3),.absent (1,5),.absent (1,9),.absent (2,4),.absent (2,6),.absent (2,8),.absent (2,9),.absent (3,5),.absent (3,8),.absent (4,6),.absent (4,8),.absent (5,7),.absent (6,8),.absent (6,9),.absent (7,9),.excl (1,4) (3,9),.excl (4,7) (5,9),.excl (0,3) (1,8),.excl (3,6) (4,9),.excl (0,7) (5,8),.excl (1,6) (3,7),.one (0,1),.one (0,9),.one (1,2),.one (1,7),.one (2,3),.one (2,5),.one (2,7),.one (3,4),.one (4,5),.one (5,6),.one (6,7),.one (7,8),.one (8,9)]
theorem t15 (v3 : ¬ p 0 4) (v5 : ¬ p 0 6) (v20 : ¬ p 2 6) (v22 : ¬ p 2 8) (v33 : ¬ p 4 8) (v12 : ¬ p 1 5) (v14 : p 1 7) : False:=by
  apply Pack.contradiction h b15
  · exact ⟨(fun v1 => c2 h v1),v3,(fun v4 => c16400 h v4 v14),v5,(fun v7 => c128 h v7),(fun v10 => c1024 h v10),v12,(fun v16 => c65536 h v16),(fun v18 => c262144 h v18),v20,v22,(fun v23 => c8404992 h v14 v23),(fun v25 => c33554432 h v25),(fun v28 => c268451840 h v14 v28),(fun v31 => c2147483648 h v31),v33,(fun v36 => c68719476736 h v36),(fun v40 => c1099511627776 h v40),(fun v41 => c2199023271936 h v14 v41),(fun v43 => c8796093022208 h v43),(fun v11 v29 => c536872960 h v11 v29),(fun v32 v38 => c279172874240 h v32 v38),(fun v2 v15 => c49156 h v2 v14 v15),(fun v26 v34 => c17246994432 h v14 v26 v34),(fun v6 v37 => c137438969920 h v6 v14 v37),(fun v13 v27 => c134225920 h v13 v27),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
end A5.Pen.P10

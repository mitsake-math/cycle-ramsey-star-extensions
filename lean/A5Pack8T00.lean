import A5Pack8C00
namespace A5.Pen.P8
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 8 p)
include h
theorem t8 (v3 : ¬ p 0 4) (v10 : ¬ p 1 5) (v16 : ¬ p 2 6) (v21 : ¬ p 3 7) : False:=by
  obtain ⟨i,j,ij,jn,par,g⟩:=h.parity
  have cover:∀i j:Fin 8,i.val<j.val → i.val%2=j.val%2 → (i.val,j.val)∈([(0,2),(0,4),(0,6),(1,3),(1,5),(1,7),(2,4),(2,6),(3,5),(3,7),(4,6),(5,7)] : List (Nat×Nat)):=by decide
  have which:=cover ⟨i,by omega⟩ ⟨j,jn⟩ ij par
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at which
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (fun v1 => c2 h v1) g
  · exact v3 g
  · exact (fun v5 => c32 h v5) g
  · exact (fun v8 => c256 h v8) g
  · exact v10 g
  · exact (fun v12 => c4096 h v12) g
  · exact (fun v14 => c16384 h v14) g
  · exact v16 g
  · exact (fun v19 => c524288 h v19) g
  · exact v21 g
  · exact (fun v23 => c8388608 h v23) g
  · exact (fun v26 => c67108864 h v26) g
def b7 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,6),.absent (1,3),.absent (1,4),.absent (1,5),.absent (1,6),.absent (1,7),.absent (2,4),.absent (2,5),.absent (2,6),.absent (3,5),.absent (4,6),.absent (5,7),.one (0,1),.one (0,3),.one (0,7),.one (1,2),.one (2,3),.one (2,7),.one (3,4),.one (3,6),.one (3,7),.one (4,5),.one (4,7),.one (5,6),.one (6,7)]
theorem t7 (v3 : ¬ p 0 4) (v10 : ¬ p 1 5) (v16 : ¬ p 2 6) (v21 : p 3 7) : False:=by
  apply Pack.contradiction h b7
  · exact ⟨(fun v1 => c2 h v1),v3,(fun v4 => c2097168 h v4 v21),(fun v5 => c32 h v5),(fun v8 => c256 h v8),(fun v9 => c2097664 h v9 v21),v10,(fun v11 => c2099200 h v11 v21),(fun v12 => c4096 h v12),(fun v14 => c16384 h v14),(fun v15 => c2129920 h v15 v21),v16,(fun v19 => c524288 h v19),(fun v23 => c8388608 h v23),(fun v26 => c67108864 h v26),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t6 (v3 : ¬ p 0 4) (v10 : ¬ p 1 5) (v16 : ¬ p 2 6) : False:=by
  by_cases v21:p 3 7
  · exact t7 h v3 v10 v16 v21
  · exact t8 h v3 v10 v16 v21
def b5 : List Pack.Bin:=[.absent (0,2),.absent (0,3),.absent (0,4),.absent (0,5),.absent (0,6),.absent (1,3),.absent (1,4),.absent (1,5),.absent (1,7),.absent (2,4),.absent (3,5),.absent (4,6),.absent (4,7),.absent (5,7),.excl (1,6) (3,7),.one (0,1),.one (0,7),.one (1,2),.one (2,3),.one (2,5),.one (2,6),.one (2,7),.one (3,4),.one (3,6),.one (4,5),.one (5,6),.one (6,7)]
theorem t5 (v3 : ¬ p 0 4) (v10 : ¬ p 1 5) (v16 : p 2 6) : False:=by
  apply Pack.contradiction h b5
  · exact ⟨(fun v1 => c2 h v1),(fun v2 => c65540 h v2 v16),v3,(fun v4 => c65552 h v4 v16),(fun v5 => c32 h v5),(fun v8 => c256 h v8),(fun v9 => c66048 h v9 v16),v10,(fun v12 => c4096 h v12),(fun v14 => c16384 h v14),(fun v19 => c524288 h v19),(fun v23 => c8388608 h v23),(fun v24 => c16842752 h v16 v24),(fun v26 => c67108864 h v26),(fun v11 v21 => c2099200 h v11 v21),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t4 (v3 : ¬ p 0 4) (v10 : ¬ p 1 5) : False:=by
  by_cases v16:p 2 6
  · exact t5 h v3 v10 v16
  · exact t6 h v3 v10 v16
def b3 : List Pack.Bin:=[.absent (0,2),.absent (0,3),.absent (0,4),.absent (0,6),.absent (1,3),.absent (1,7),.absent (2,4),.absent (2,7),.absent (3,5),.absent (3,6),.absent (4,6),.absent (4,7),.absent (5,7),.excl (1,6) (3,7),.excl (0,5) (2,6),.one (0,1),.one (0,7),.one (1,2),.one (1,4),.one (1,5),.one (2,3),.one (2,5),.one (3,4),.one (4,5),.one (5,6),.one (6,7)]
theorem t3 (v3 : ¬ p 0 4) (v10 : p 1 5) : False:=by
  apply Pack.contradiction h b3
  · exact ⟨(fun v1 => c2 h v1),(fun v2 => c1028 h v2 v10),v3,(fun v5 => c32 h v5),(fun v8 => c256 h v8),(fun v12 => c4096 h v12),(fun v14 => c16384 h v14),(fun v17 => c132096 h v10 v17),(fun v19 => c524288 h v19),(fun v20 => c1049600 h v10 v20),(fun v23 => c8388608 h v23),(fun v24 => c16778240 h v10 v24),(fun v26 => c67108864 h v26),(fun v11 v21 => c2099200 h v11 v21),(fun v4 v16 => c65552 h v4 v16),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t2 (v3 : ¬ p 0 4) : False:=by
  by_cases v10:p 1 5
  · exact t3 h v3 v10
  · exact t4 h v3 v10
def b1 : List Pack.Bin:=[.absent (0,2),.absent (0,6),.absent (1,3),.absent (1,6),.absent (1,7),.absent (2,4),.absent (2,5),.absent (2,7),.absent (3,5),.absent (3,6),.absent (4,6),.absent (5,7),.excl (0,3) (1,5),.excl (0,5) (2,6),.excl (1,4) (3,7),.one (0,1),.one (0,4),.one (0,7),.one (1,2),.one (2,3),.one (3,4),.one (4,5),.one (4,7),.one (5,6),.one (6,7)]
theorem t1 (v3 : p 0 4) : False:=by
  apply Pack.contradiction h b1
  · exact ⟨(fun v1 => c2 h v1),(fun v5 => c32 h v5),(fun v8 => c256 h v8),(fun v11 => c2056 h v3 v11),(fun v12 => c4096 h v12),(fun v14 => c16384 h v14),(fun v15 => c32776 h v3 v15),(fun v17 => c131080 h v3 v17),(fun v19 => c524288 h v19),(fun v20 => c1048584 h v3 v20),(fun v23 => c8388608 h v23),(fun v26 => c67108864 h v26),(fun v2 v10 => c1028 h v2 v10),(fun v4 v16 => c65552 h v4 v16),(fun v9 v21 => c2097664 h v9 v21),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
end A5.Pen.P8

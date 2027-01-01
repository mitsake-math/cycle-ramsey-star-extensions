import A5Pack7C00
namespace A5.Pen.P7
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 7 p)
include h
def b2 : List Pack.Bin:=[.absent (0,2),.absent (0,3),.absent (0,5),.absent (1,3),.absent (1,6),.absent (2,4),.absent (3,5),.absent (4,6),.excl (0,4) (2,5),.excl (1,5) (3,6),.excl (1,4) (2,6),.one (0,1),.one (0,6),.one (1,2),.one (2,3),.one (3,4),.one (4,5),.one (5,6)]
theorem t2 (v2 : ¬ p 0 3) : False:=by
  apply Pack.contradiction h b2
  · exact ⟨(fun v1 => c2 h v1),v2,(fun v4 => c16 h v4),(fun v7 => c128 h v7),(fun v10 => c1024 h v10),(fun v12 => c4096 h v12),(fun v16 => c65536 h v16),(fun v19 => c524288 h v19),(fun v3 v13 => c8200 h v3 v13),(fun v9 v17 => c131584 h v9 v17),(fun v8 v14 => c16640 h v8 v14),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
def b1 : List Pack.Bin:=[.absent (0,2),.absent (0,5),.absent (1,3),.absent (1,5),.absent (1,6),.absent (2,4),.absent (2,5),.absent (3,5),.absent (4,6),.excl (0,4) (2,6),.excl (1,4) (3,6),.one (0,1),.one (0,3),.one (0,6),.one (1,2),.one (2,3),.one (3,4),.one (4,5),.one (5,6)]
theorem t1 (v2 : p 0 3) : False:=by
  apply Pack.contradiction h b1
  · exact ⟨(fun v1 => c2 h v1),(fun v4 => c16 h v4),(fun v7 => c128 h v7),(fun v9 => c516 h v2 v9),(fun v10 => c1024 h v10),(fun v12 => c4096 h v12),(fun v13 => c8196 h v2 v13),(fun v16 => c65536 h v16),(fun v19 => c524288 h v19),(fun v3 v14 => c16392 h v3 v14),(fun v8 v17 => c131328 h v8 v17),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t0  : False:=by
  by_cases v2:p 0 3
  · exact t1 h  v2
  · exact t2 h  v2
end A5.Pen.P7

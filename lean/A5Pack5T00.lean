import A5Pack5C00
namespace A5.Pen.P5
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 5 p)
include h
def b0 : List Pack.Bin:=[.absent (0,2),.absent (0,3),.absent (1,3),.absent (1,4),.absent (2,4),.one (0,1),.one (0,4),.one (1,2),.one (2,3),.one (3,4)]
theorem t0  : False:=by
  apply Pack.contradiction h b0
  · exact ⟨(fun v1 => c2 h v1),(fun v2 => c4 h v2),(fun v5 => c32 h v5),(fun v6 => c64 h v6),(fun v8 => c256 h v8),trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
end A5.Pen.P5

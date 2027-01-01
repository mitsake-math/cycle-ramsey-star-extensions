import A5Pack12T05
namespace A5.Pen.P12
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 12 p)
include h
theorem t0  : False:=by
  by_cases v3:p 0 4
  · exact t1 h  v3
  · exact t4 h  v3
end A5.Pen.P12

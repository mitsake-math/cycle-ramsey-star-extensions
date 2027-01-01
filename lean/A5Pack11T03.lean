import A5Pack11T02
namespace A5.Pen.P11
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 11 p)
include h
theorem t0  : False:=by
  by_cases v3:p 0 4
  · exact t1 h  v3
  · exact t6 h  v3
end A5.Pen.P11

import A5Pack11T03
namespace A5.Pen.P11
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 11 p)
include h
theorem impossible:False:=t0 h
#print axioms impossible
end A5.Pen.P11

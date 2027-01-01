import A5Pack12T06
namespace A5.Pen.P12
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 12 p)
include h
theorem impossible:False:=t0 h
#print axioms impossible
end A5.Pen.P12

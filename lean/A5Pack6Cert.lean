import A5Pack6T00
namespace A5.Pen.P6
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 6 p)
include h
theorem impossible:False:=t0 h
#print axioms impossible
end A5.Pen.P6

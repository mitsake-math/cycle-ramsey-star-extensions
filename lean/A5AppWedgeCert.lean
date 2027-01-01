import A5AppWedgeT02
namespace A5.App.FWedge
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem impossible (r0:R 0 1) (r1:R 0 2) (b0:B 0 1) (b1:B 0 2):False:=t0 h r0 r1 b0 b1
#print axioms impossible
end A5.App.FWedge

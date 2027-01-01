import A5AppQuadStarT99
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem impossible :False:=t0 h 
#print axioms impossible
end A5.App.FQuadStar

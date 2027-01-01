import A5AppTwoPairsT03
namespace A5.App.FTwoPairs
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem impossible (r0:R 0 1) (r9:R 2 3) (b0:B 0 1) (b9:B 2 3):False:=t0 h r0 r9 b0 b9
#print axioms impossible
end A5.App.FTwoPairs

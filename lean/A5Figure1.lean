import A5FiniteGraphLiteral
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Upper-triangle row masks for the edge set [(0, 1), (1, 2), (2, 3), (3, 4)].
def fivePathRows:List Nat:=[2, 4, 8, 16]
theorem fivePathDegree:DegreeEvent (rel (fromBits 10 fivePathRows)) 8 4 5:=
  checkedRow 8 4 10 5 fivePathRows (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms fivePathDegree
end A5.FiniteCheck

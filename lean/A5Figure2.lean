import A5FiniteGraphLiteral
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Upper-triangle row masks for the edge set [(0, 1), (0, 2), (1, 2)].
def triangleRows:List Nat:=[6, 4]
theorem triangleDegree:DegreeEvent (rel (fromBits 10 triangleRows)) 8 4 6:=
  checkedRow 8 4 10 6 triangleRows (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms triangleDegree
end A5.FiniteCheck

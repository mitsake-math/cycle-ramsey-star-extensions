import A5FiniteGraphLiteral
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Upper-triangle row masks for the edge set [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (0, 4), (4, 5)].
def diamondTailRows:List Nat:=[30, 12, 0, 0, 32]
theorem diamondTailDegree:DegreeEvent (rel (fromBits 13 diamondTailRows)) 10 5 6:=
  checkedRow 10 5 13 6 diamondTailRows (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms diamondTailDegree
end A5.FiniteCheck

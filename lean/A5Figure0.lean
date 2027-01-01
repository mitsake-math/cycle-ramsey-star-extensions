import A5FiniteGraphLiteral
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Upper-triangle row masks for the edge set [(0, 1), (2, 3), (4, 5), (6, 7)].
def fourMatchRows:List Nat:=[2, 0, 8, 0, 32, 0, 128]
theorem fourMatchDegree:DegreeEvent (rel (fromBits 10 fourMatchRows)) 8 4 4:=
  checkedRow 8 4 10 4 fourMatchRows (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms fourMatchDegree
end A5.FiniteCheck

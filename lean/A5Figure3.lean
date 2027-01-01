import A5FiniteGraphLiteral
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Upper-triangle row masks for the edge set [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (2, 3)].
def twoTrianglesRows:List Nat:=[6, 4, 8, 48, 32]
theorem twoTrianglesDegree:DegreeEvent (rel (fromBits 13 twoTrianglesRows)) 10 5 5:=
  checkedRow 10 5 13 5 twoTrianglesRows (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms twoTrianglesDegree
end A5.FiniteCheck

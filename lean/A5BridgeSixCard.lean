import A5FastB000
namespace A5.Components
open ColourWords
attribute [local irreducible] bCount
theorem bridgeSix:ordinaryB 6=11968:=by
  have es:edges (List.finRange 6)=[(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]:=by decide +kernel
  exact (bRoot 6).trans ((congrArg (bCount (List.finRange 6) []) es).trans fastNode0_0)
#print axioms bridgeSix
end A5.Components

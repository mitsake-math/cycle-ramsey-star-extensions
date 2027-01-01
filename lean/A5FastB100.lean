import A5FastB200
import A5FastBridgeLemma
namespace A5.Components
attribute [local irreducible] bCount
theorem fastNode1_0:bCount (List.finRange 6) [] [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=4624:=typedJoin (List.finRange 6) [] (0,2) [(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 1558 3066 fastNode2_0 fastNode2_2
theorem fastNode1_1:bCount (List.finRange 6) [(0,1)] [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=7344:=typedJoin (List.finRange 6) [(0,1)] (0,2) [(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 3066 4278 fastNode2_1 fastNode2_3
end A5.Components

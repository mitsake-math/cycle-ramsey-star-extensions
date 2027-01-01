import A5Bridge6Chunk00
import A5Bridge6Chunk08
import A5FastBridgeLemma
namespace A5.Components
attribute [local irreducible] bCount
theorem fastNode6_0:bCount (List.finRange 6) [] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=typedJoin (List.finRange 6) [] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 0 b6piece0 b6piece64
theorem fastNode6_1:bCount (List.finRange 6) [(0,1)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=typedJoin (List.finRange 6) [(0,1)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 0 b6piece1 b6piece65
theorem fastNode6_2:bCount (List.finRange 6) [(0,2)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=typedJoin (List.finRange 6) [(0,2)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 0 b6piece2 b6piece66
theorem fastNode6_3:bCount (List.finRange 6) [(0,1),(0,2)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=173:=typedJoin (List.finRange 6) [(0,1),(0,2)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 62 111 b6piece3 b6piece67
theorem fastNode6_4:bCount (List.finRange 6) [(0,3)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=typedJoin (List.finRange 6) [(0,3)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 0 b6piece4 b6piece68
theorem fastNode6_5:bCount (List.finRange 6) [(0,1),(0,3)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=136:=typedJoin (List.finRange 6) [(0,1),(0,3)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 62 74 b6piece5 b6piece69
theorem fastNode6_6:bCount (List.finRange 6) [(0,2),(0,3)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=136:=typedJoin (List.finRange 6) [(0,2),(0,3)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 36 100 b6piece6 b6piece70
theorem fastNode6_7:bCount (List.finRange 6) [(0,1),(0,2),(0,3)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=211:=typedJoin (List.finRange 6) [(0,1),(0,2),(0,3)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 92 119 b6piece7 b6piece71
end A5.Components

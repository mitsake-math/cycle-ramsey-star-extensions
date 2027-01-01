import A5Bridge6Chunk04
import A5Bridge6Chunk12
import A5FastBridgeLemma
namespace A5.Components
attribute [local irreducible] bCount
theorem fastNode6_32:bCount (List.finRange 6) [(1,2)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=typedJoin (List.finRange 6) [(1,2)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 0 b6piece32 b6piece96
theorem fastNode6_33:bCount (List.finRange 6) [(0,1),(1,2)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=typedJoin (List.finRange 6) [(0,1),(1,2)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 0 b6piece33 b6piece97
theorem fastNode6_34:bCount (List.finRange 6) [(0,2),(1,2)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=typedJoin (List.finRange 6) [(0,2),(1,2)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 0 b6piece34 b6piece98
theorem fastNode6_35:bCount (List.finRange 6) [(0,1),(0,2),(1,2)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=193:=typedJoin (List.finRange 6) [(0,1),(0,2),(1,2)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 74 119 b6piece35 b6piece99
theorem fastNode6_36:bCount (List.finRange 6) [(0,3),(1,2)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=typedJoin (List.finRange 6) [(0,3),(1,2)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 0 b6piece36 b6piece100
theorem fastNode6_37:bCount (List.finRange 6) [(0,1),(0,3),(1,2)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=230:=typedJoin (List.finRange 6) [(0,1),(0,3),(1,2)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 111 119 b6piece37 b6piece101
theorem fastNode6_38:bCount (List.finRange 6) [(0,2),(0,3),(1,2)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=230:=typedJoin (List.finRange 6) [(0,2),(0,3),(1,2)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 100 130 b6piece38 b6piece102
theorem fastNode6_39:bCount (List.finRange 6) [(0,1),(0,2),(0,3),(1,2)] [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=249:=typedJoin (List.finRange 6) [(0,1),(0,2),(0,3),(1,2)] (1,3) [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 119 130 b6piece39 b6piece103
end A5.Components

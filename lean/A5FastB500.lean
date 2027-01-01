import A5FastB600
import A5FastB604
import A5FastBridgeLemma
namespace A5.Components
attribute [local irreducible] bCount
theorem fastNode5_0:bCount (List.finRange 6) [] [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=typedJoin (List.finRange 6) [] (1,2) [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 0 fastNode6_0 fastNode6_32
theorem fastNode5_1:bCount (List.finRange 6) [(0,1)] [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=typedJoin (List.finRange 6) [(0,1)] (1,2) [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 0 fastNode6_1 fastNode6_33
theorem fastNode5_2:bCount (List.finRange 6) [(0,2)] [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=typedJoin (List.finRange 6) [(0,2)] (1,2) [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 0 fastNode6_2 fastNode6_34
theorem fastNode5_3:bCount (List.finRange 6) [(0,1),(0,2)] [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=366:=typedJoin (List.finRange 6) [(0,1),(0,2)] (1,2) [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 173 193 fastNode6_3 fastNode6_35
theorem fastNode5_4:bCount (List.finRange 6) [(0,3)] [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=typedJoin (List.finRange 6) [(0,3)] (1,2) [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 0 fastNode6_4 fastNode6_36
theorem fastNode5_5:bCount (List.finRange 6) [(0,1),(0,3)] [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=366:=typedJoin (List.finRange 6) [(0,1),(0,3)] (1,2) [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 136 230 fastNode6_5 fastNode6_37
theorem fastNode5_6:bCount (List.finRange 6) [(0,2),(0,3)] [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=366:=typedJoin (List.finRange 6) [(0,2),(0,3)] (1,2) [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 136 230 fastNode6_6 fastNode6_38
theorem fastNode5_7:bCount (List.finRange 6) [(0,1),(0,2),(0,3)] [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=460:=typedJoin (List.finRange 6) [(0,1),(0,2),(0,3)] (1,2) [(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 211 249 fastNode6_7 fastNode6_39
end A5.Components

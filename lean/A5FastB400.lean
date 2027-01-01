import A5FastB500
import A5FastB502
import A5FastBridgeLemma
namespace A5.Components
attribute [local irreducible] bCount
theorem fastNode4_0:bCount (List.finRange 6) [] [(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=typedJoin (List.finRange 6) [] (0,5) [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 0 fastNode5_0 fastNode5_16
theorem fastNode4_1:bCount (List.finRange 6) [(0,1)] [(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=366:=typedJoin (List.finRange 6) [(0,1)] (0,5) [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 366 fastNode5_1 fastNode5_17
theorem fastNode4_2:bCount (List.finRange 6) [(0,2)] [(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=366:=typedJoin (List.finRange 6) [(0,2)] (0,5) [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 366 fastNode5_2 fastNode5_18
theorem fastNode4_3:bCount (List.finRange 6) [(0,1),(0,2)] [(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=826:=typedJoin (List.finRange 6) [(0,1),(0,2)] (0,5) [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 366 460 fastNode5_3 fastNode5_19
theorem fastNode4_4:bCount (List.finRange 6) [(0,3)] [(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=366:=typedJoin (List.finRange 6) [(0,3)] (0,5) [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 0 366 fastNode5_4 fastNode5_20
theorem fastNode4_5:bCount (List.finRange 6) [(0,1),(0,3)] [(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=826:=typedJoin (List.finRange 6) [(0,1),(0,3)] (0,5) [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 366 460 fastNode5_5 fastNode5_21
theorem fastNode4_6:bCount (List.finRange 6) [(0,2),(0,3)] [(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=826:=typedJoin (List.finRange 6) [(0,2),(0,3)] (0,5) [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 366 460 fastNode5_6 fastNode5_22
theorem fastNode4_7:bCount (List.finRange 6) [(0,1),(0,2),(0,3)] [(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=1048:=typedJoin (List.finRange 6) [(0,1),(0,2),(0,3)] (0,5) [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] 460 588 fastNode5_7 fastNode5_23
end A5.Components

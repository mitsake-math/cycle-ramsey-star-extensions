import A5BridgePieces
namespace A5.Components
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem b6piece0:bCount (List.finRange 6) [] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece1:bCount (List.finRange 6) [(0,1)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece2:bCount (List.finRange 6) [(0,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece3:bCount (List.finRange 6) [(0,1),(0,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=62:=by decide +kernel
theorem b6piece4:bCount (List.finRange 6) [(0,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece5:bCount (List.finRange 6) [(0,1),(0,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=62:=by decide +kernel
theorem b6piece6:bCount (List.finRange 6) [(0,2),(0,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=36:=by decide +kernel
theorem b6piece7:bCount (List.finRange 6) [(0,1),(0,2),(0,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=92:=by decide +kernel
end A5.Components

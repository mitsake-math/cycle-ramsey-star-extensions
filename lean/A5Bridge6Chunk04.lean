import A5BridgePieces
namespace A5.Components
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem b6piece32:bCount (List.finRange 6) [(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece33:bCount (List.finRange 6) [(0,1),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece34:bCount (List.finRange 6) [(0,2),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece35:bCount (List.finRange 6) [(0,1),(0,2),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=74:=by decide +kernel
theorem b6piece36:bCount (List.finRange 6) [(0,3),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece37:bCount (List.finRange 6) [(0,1),(0,3),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=111:=by decide +kernel
theorem b6piece38:bCount (List.finRange 6) [(0,2),(0,3),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=100:=by decide +kernel
theorem b6piece39:bCount (List.finRange 6) [(0,1),(0,2),(0,3),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=119:=by decide +kernel
end A5.Components

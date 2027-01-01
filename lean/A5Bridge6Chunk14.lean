import A5BridgePieces
namespace A5.Components
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem b6piece112:bCount (List.finRange 6) [(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece113:bCount (List.finRange 6) [(0,1),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=140:=by decide +kernel
theorem b6piece114:bCount (List.finRange 6) [(0,2),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=152:=by decide +kernel
theorem b6piece115:bCount (List.finRange 6) [(0,1),(0,2),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=153:=by decide +kernel
theorem b6piece116:bCount (List.finRange 6) [(0,3),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=152:=by decide +kernel
theorem b6piece117:bCount (List.finRange 6) [(0,1),(0,3),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=153:=by decide +kernel
theorem b6piece118:bCount (List.finRange 6) [(0,2),(0,3),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=168:=by decide +kernel
theorem b6piece119:bCount (List.finRange 6) [(0,1),(0,2),(0,3),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=168:=by decide +kernel
end A5.Components

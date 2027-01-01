import A5BridgePieces
namespace A5.Components
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem b6piece104:bCount (List.finRange 6) [(0,4),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece105:bCount (List.finRange 6) [(0,1),(0,4),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=140:=by decide +kernel
theorem b6piece106:bCount (List.finRange 6) [(0,2),(0,4),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=152:=by decide +kernel
theorem b6piece107:bCount (List.finRange 6) [(0,1),(0,2),(0,4),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=153:=by decide +kernel
theorem b6piece108:bCount (List.finRange 6) [(0,3),(0,4),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=152:=by decide +kernel
theorem b6piece109:bCount (List.finRange 6) [(0,1),(0,3),(0,4),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=153:=by decide +kernel
theorem b6piece110:bCount (List.finRange 6) [(0,2),(0,3),(0,4),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=168:=by decide +kernel
theorem b6piece111:bCount (List.finRange 6) [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=168:=by decide +kernel
end A5.Components

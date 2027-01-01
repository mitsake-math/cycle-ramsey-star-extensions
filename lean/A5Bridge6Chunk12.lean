import A5BridgePieces
namespace A5.Components
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem b6piece96:bCount (List.finRange 6) [(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece97:bCount (List.finRange 6) [(0,1),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece98:bCount (List.finRange 6) [(0,2),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece99:bCount (List.finRange 6) [(0,1),(0,2),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=119:=by decide +kernel
theorem b6piece100:bCount (List.finRange 6) [(0,3),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece101:bCount (List.finRange 6) [(0,1),(0,3),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=119:=by decide +kernel
theorem b6piece102:bCount (List.finRange 6) [(0,2),(0,3),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=130:=by decide +kernel
theorem b6piece103:bCount (List.finRange 6) [(0,1),(0,2),(0,3),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=130:=by decide +kernel
end A5.Components

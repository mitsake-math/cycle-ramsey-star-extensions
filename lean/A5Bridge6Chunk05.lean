import A5BridgePieces
namespace A5.Components
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem b6piece40:bCount (List.finRange 6) [(0,4),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece41:bCount (List.finRange 6) [(0,1),(0,4),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=90:=by decide +kernel
theorem b6piece42:bCount (List.finRange 6) [(0,2),(0,4),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=78:=by decide +kernel
theorem b6piece43:bCount (List.finRange 6) [(0,1),(0,2),(0,4),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=96:=by decide +kernel
theorem b6piece44:bCount (List.finRange 6) [(0,3),(0,4),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=108:=by decide +kernel
theorem b6piece45:bCount (List.finRange 6) [(0,1),(0,3),(0,4),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=139:=by decide +kernel
theorem b6piece46:bCount (List.finRange 6) [(0,2),(0,3),(0,4),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=124:=by decide +kernel
theorem b6piece47:bCount (List.finRange 6) [(0,1),(0,2),(0,3),(0,4),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=153:=by decide +kernel
end A5.Components

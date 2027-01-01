import A5BridgePieces
namespace A5.Components
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem b6piece80:bCount (List.finRange 6) [(0,5),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece81:bCount (List.finRange 6) [(0,1),(0,5),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=90:=by decide +kernel
theorem b6piece82:bCount (List.finRange 6) [(0,2),(0,5),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=108:=by decide +kernel
theorem b6piece83:bCount (List.finRange 6) [(0,1),(0,2),(0,5),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=139:=by decide +kernel
theorem b6piece84:bCount (List.finRange 6) [(0,3),(0,5),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=78:=by decide +kernel
theorem b6piece85:bCount (List.finRange 6) [(0,1),(0,3),(0,5),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=96:=by decide +kernel
theorem b6piece86:bCount (List.finRange 6) [(0,2),(0,3),(0,5),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=124:=by decide +kernel
theorem b6piece87:bCount (List.finRange 6) [(0,1),(0,2),(0,3),(0,5),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=153:=by decide +kernel
end A5.Components

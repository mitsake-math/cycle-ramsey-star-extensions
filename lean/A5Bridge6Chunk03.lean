import A5BridgePieces
namespace A5.Components
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem b6piece24:bCount (List.finRange 6) [(0,4),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=20:=by decide +kernel
theorem b6piece25:bCount (List.finRange 6) [(0,1),(0,4),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=56:=by decide +kernel
theorem b6piece26:bCount (List.finRange 6) [(0,2),(0,4),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=30:=by decide +kernel
theorem b6piece27:bCount (List.finRange 6) [(0,1),(0,2),(0,4),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=86:=by decide +kernel
theorem b6piece28:bCount (List.finRange 6) [(0,3),(0,4),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=30:=by decide +kernel
theorem b6piece29:bCount (List.finRange 6) [(0,1),(0,3),(0,4),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=86:=by decide +kernel
theorem b6piece30:bCount (List.finRange 6) [(0,2),(0,3),(0,4),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=50:=by decide +kernel
theorem b6piece31:bCount (List.finRange 6) [(0,1),(0,2),(0,3),(0,4),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=140:=by decide +kernel
end A5.Components

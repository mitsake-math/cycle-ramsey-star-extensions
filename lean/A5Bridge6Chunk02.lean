import A5BridgePieces
namespace A5.Components
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem b6piece16:bCount (List.finRange 6) [(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece17:bCount (List.finRange 6) [(0,1),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=46:=by decide +kernel
theorem b6piece18:bCount (List.finRange 6) [(0,2),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=28:=by decide +kernel
theorem b6piece19:bCount (List.finRange 6) [(0,1),(0,2),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=72:=by decide +kernel
theorem b6piece20:bCount (List.finRange 6) [(0,3),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=28:=by decide +kernel
theorem b6piece21:bCount (List.finRange 6) [(0,1),(0,3),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=72:=by decide +kernel
theorem b6piece22:bCount (List.finRange 6) [(0,2),(0,3),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=44:=by decide +kernel
theorem b6piece23:bCount (List.finRange 6) [(0,1),(0,2),(0,3),(0,5)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=114:=by decide +kernel
end A5.Components

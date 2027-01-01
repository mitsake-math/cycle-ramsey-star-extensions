import A5BridgePieces
namespace A5.Components
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem b6piece8:bCount (List.finRange 6) [(0,4)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=0:=by decide +kernel
theorem b6piece9:bCount (List.finRange 6) [(0,1),(0,4)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=46:=by decide +kernel
theorem b6piece10:bCount (List.finRange 6) [(0,2),(0,4)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=28:=by decide +kernel
theorem b6piece11:bCount (List.finRange 6) [(0,1),(0,2),(0,4)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=72:=by decide +kernel
theorem b6piece12:bCount (List.finRange 6) [(0,3),(0,4)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=28:=by decide +kernel
theorem b6piece13:bCount (List.finRange 6) [(0,1),(0,3),(0,4)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=72:=by decide +kernel
theorem b6piece14:bCount (List.finRange 6) [(0,2),(0,3),(0,4)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=44:=by decide +kernel
theorem b6piece15:bCount (List.finRange 6) [(0,1),(0,2),(0,3),(0,4)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=114:=by decide +kernel
end A5.Components

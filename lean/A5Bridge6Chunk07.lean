import A5BridgePieces
namespace A5.Components
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem b6piece56:bCount (List.finRange 6) [(0,4),(0,5),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=86:=by decide +kernel
theorem b6piece57:bCount (List.finRange 6) [(0,1),(0,4),(0,5),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=112:=by decide +kernel
theorem b6piece58:bCount (List.finRange 6) [(0,2),(0,4),(0,5),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=92:=by decide +kernel
theorem b6piece59:bCount (List.finRange 6) [(0,1),(0,2),(0,4),(0,5),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=120:=by decide +kernel
theorem b6piece60:bCount (List.finRange 6) [(0,3),(0,4),(0,5),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=138:=by decide +kernel
theorem b6piece61:bCount (List.finRange 6) [(0,1),(0,3),(0,4),(0,5),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=181:=by decide +kernel
theorem b6piece62:bCount (List.finRange 6) [(0,2),(0,3),(0,4),(0,5),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=156:=by decide +kernel
theorem b6piece63:bCount (List.finRange 6) [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=201:=by decide +kernel
end A5.Components

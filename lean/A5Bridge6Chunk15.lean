import A5BridgePieces
namespace A5.Components
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem b6piece120:bCount (List.finRange 6) [(0,4),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=174:=by decide +kernel
theorem b6piece121:bCount (List.finRange 6) [(0,1),(0,4),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=180:=by decide +kernel
theorem b6piece122:bCount (List.finRange 6) [(0,2),(0,4),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=200:=by decide +kernel
theorem b6piece123:bCount (List.finRange 6) [(0,1),(0,2),(0,4),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=201:=by decide +kernel
theorem b6piece124:bCount (List.finRange 6) [(0,3),(0,4),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=200:=by decide +kernel
theorem b6piece125:bCount (List.finRange 6) [(0,1),(0,3),(0,4),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=201:=by decide +kernel
theorem b6piece126:bCount (List.finRange 6) [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=226:=by decide +kernel
theorem b6piece127:bCount (List.finRange 6) [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3)] [(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]=226:=by decide +kernel
end A5.Components

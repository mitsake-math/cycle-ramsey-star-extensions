import A5FourNumericBase
namespace A5.Components
open TCount
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
theorem choose14f:binom 14 5=2002:=by decide +kernel
theorem choose14s:binom 14 6=3003:=by decide +kernel
theorem choose14t:binom 14 7=3432:=by decide +kernel
theorem row14PlainS:sFourValue 14=4554550:=(valueFourAny 14 2002 3003 3432 choose14f choose14s choose14t).trans rfl
theorem row14Num3:let H:=finiteHost 14;countS (allGraphs H.all H.nd) (fun G=>InSlot H G 4)=4554550:=
  fourNumericBase 14 4554550 row14PlainS
#print axioms row14Num3
end A5.Components

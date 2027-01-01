import A5FourSlotFormula
import A5NineSpectra
namespace A5.Components
open TCount
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem row14Num2:topNumber 14 (4-1)=1548:=by
  change topNumber 14 3=1548;rw [Hthree];decide +kernel
#print axioms row14Num2
end A5.Components

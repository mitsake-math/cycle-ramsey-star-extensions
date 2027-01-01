import A5FourSlotFormula
import A5NineSpectra
namespace A5.Components
open TCount
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem row14Num1:lowNumber 14 4=167714:=by
  change rankG 14 0+(rankG 14 1+(rankG 14 2+(rankG 14 3+0)))=167714
  rw [cOrd14x0,cOrd14x1,cOrd14x2,cOrd14x3]
#print axioms row14Num1
end A5.Components

import A5FourSlotFormula
import A5NineSpectra
namespace A5.Components
open TCount
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem row14Num0:bridgeNumber 14 4=4869865:=by
  rw [bridgeNumber,bridgeEvalSmall 14 4 (by decide),cOrd14x4,bOrd14x4]
#print axioms row14Num0
end A5.Components

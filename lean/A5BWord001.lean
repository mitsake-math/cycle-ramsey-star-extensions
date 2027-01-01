import A5TruthData14
import A5LoopCatalog
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem bx1:advance step [false,false,false,false,false,false,true] 21 1<truth14.size ∧ truth14.get (advance step [false,false,false,false,false,false,true] 21 1)=cnfBlock 14 [false,false,false,false,false,false,true] clauses:=by decide +kernel
end A5.Interval.Seven

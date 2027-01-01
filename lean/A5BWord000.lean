import A5TruthData14
import A5LoopCatalog
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem bx0:advance step [false,false,false,false,false,false,false] 21 1<truth14.size ∧ truth14.get (advance step [false,false,false,false,false,false,false] 21 1)=cnfBlock 14 [false,false,false,false,false,false,false] clauses:=by decide +kernel
end A5.Interval.Seven

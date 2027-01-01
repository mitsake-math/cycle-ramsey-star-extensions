import A5TruthData13
import A5TruthData14
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt14_128:Segment (truthCheck step 13 truth13 truth14) 128 130:=segChecked (a:=128) (c:=2) (by decide +kernel)
theorem br14_128:Segment (truthCheck step 13 truth13 truth14) 128 130:=bt14_128
end A5.Interval.Seven

import A5TruthData00
import A5TruthData01
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt1_0:Segment (truthCheck step 0 truth0 truth1) 0 4:=segChecked (a:=0) (c:=4) (by decide +kernel)
theorem br1_0:Segment (truthCheck step 0 truth0 truth1) 0 4:=bt1_0
end A5.Interval.Seven

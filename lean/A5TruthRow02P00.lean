import A5TruthData01
import A5TruthData02
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt2_0:Segment (truthCheck step 1 truth1 truth2) 0 12:=segChecked (a:=0) (c:=12) (by decide +kernel)
theorem br2_0:Segment (truthCheck step 1 truth1 truth2) 0 12:=bt2_0
end A5.Interval.Seven

import A5IntervalData01
import A5IntervalData02
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch2p0b0:Segment (check step 1 lev1 lev2) 0 62:=segChecked (a:=0) (c:=62) (by decide +kernel)
theorem ch2p0:Segment (check step 1 lev1 lev2) 0 62:=ch2p0b0
end A5.Interval.Seven

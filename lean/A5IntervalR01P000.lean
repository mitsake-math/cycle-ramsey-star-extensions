import A5IntervalData00
import A5IntervalData01
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch1p0b0:Segment (check step 0 lev0 lev1) 0 6:=segChecked (a:=0) (c:=6) (by decide +kernel)
theorem ch1p0:Segment (check step 0 lev0 lev1) 0 6:=ch1p0b0
end A5.Interval.Seven

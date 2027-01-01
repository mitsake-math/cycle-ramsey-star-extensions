import A5IntervalData20
import A5IntervalData21
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch21p0b0:Segment (check step 20 lev20 lev21) 0 1:=segChecked (a:=0) (c:=1) (by decide +kernel)
theorem ch21p0:Segment (check step 20 lev20 lev21) 0 1:=ch21p0b0
end A5.Interval.Seven

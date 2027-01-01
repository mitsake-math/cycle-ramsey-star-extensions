import A5IntervalData19
import A5IntervalData20
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch20p0b0:Segment (check step 19 lev19 lev20) 0 3:=segChecked (a:=0) (c:=3) (by decide +kernel)
theorem ch20p0:Segment (check step 19 lev19 lev20) 0 3:=ch20p0b0
end A5.Interval.Seven

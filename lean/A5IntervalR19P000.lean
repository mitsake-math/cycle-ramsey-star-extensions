import A5IntervalData18
import A5IntervalData19
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch19p0b0:Segment (check step 18 lev18 lev19) 0 9:=segChecked (a:=0) (c:=9) (by decide +kernel)
theorem ch19p0:Segment (check step 18 lev18 lev19) 0 9:=ch19p0b0
end A5.Interval.Seven

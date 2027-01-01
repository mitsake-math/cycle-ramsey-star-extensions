import A5IntervalData17
import A5IntervalData18
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch18p0b0:Segment (check step 17 lev17 lev18) 0 27:=segChecked (a:=0) (c:=27) (by decide +kernel)
theorem ch18p0:Segment (check step 17 lev17 lev18) 0 27:=ch18p0b0
end A5.Interval.Seven

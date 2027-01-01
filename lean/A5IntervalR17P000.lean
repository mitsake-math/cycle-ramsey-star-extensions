import A5IntervalData16
import A5IntervalData17
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch17p0b0:Segment (check step 16 lev16 lev17) 0 81:=segChecked (a:=0) (c:=81) (by decide +kernel)
theorem ch17p0:Segment (check step 16 lev16 lev17) 0 81:=ch17p0b0
end A5.Interval.Seven

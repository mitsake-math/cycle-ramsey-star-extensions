import A5IntervalData04
import A5IntervalData05
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch5p10b60:Segment (check step 4 lev4 lev5) 7680 7695:=segChecked (a:=7680) (c:=15) (by decide +kernel)
theorem ch5p10:Segment (check step 4 lev4 lev5) 7680 7695:=ch5p10b60
end A5.Interval.Seven

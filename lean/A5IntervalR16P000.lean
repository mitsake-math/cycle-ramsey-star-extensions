import A5IntervalData15
import A5IntervalData16
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch16p0b0:Segment (check step 15 lev15 lev16) 0 128:=segChecked (a:=0) (c:=128) (by decide +kernel)
private theorem ch16p0b1:Segment (check step 15 lev15 lev16) 128 243:=segChecked (a:=128) (c:=115) (by decide +kernel)
theorem ch16p0:Segment (check step 15 lev15 lev16) 0 243:=(segMerge ch16p0b0 ch16p0b1)
end A5.Interval.Seven

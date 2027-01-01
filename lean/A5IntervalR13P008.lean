import A5IntervalData12
import A5IntervalData13
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch13p8b48:Segment (check step 12 lev12 lev13) 6144 6272:=segChecked (a:=6144) (c:=128) (by decide +kernel)
private theorem ch13p8b49:Segment (check step 12 lev12 lev13) 6272 6303:=segChecked (a:=6272) (c:=31) (by decide +kernel)
theorem ch13p8:Segment (check step 12 lev12 lev13) 6144 6303:=(segMerge ch13p8b48 ch13p8b49)
end A5.Interval.Seven

import A5IntervalData12
import A5IntervalData13
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch13p2b12:Segment (check step 12 lev12 lev13) 1536 1664:=segChecked (a:=1536) (c:=128) (by decide +kernel)
private theorem ch13p2b13:Segment (check step 12 lev12 lev13) 1664 1792:=segChecked (a:=1664) (c:=128) (by decide +kernel)
private theorem ch13p2b14:Segment (check step 12 lev12 lev13) 1792 1920:=segChecked (a:=1792) (c:=128) (by decide +kernel)
private theorem ch13p2b15:Segment (check step 12 lev12 lev13) 1920 2048:=segChecked (a:=1920) (c:=128) (by decide +kernel)
private theorem ch13p2b16:Segment (check step 12 lev12 lev13) 2048 2176:=segChecked (a:=2048) (c:=128) (by decide +kernel)
private theorem ch13p2b17:Segment (check step 12 lev12 lev13) 2176 2304:=segChecked (a:=2176) (c:=128) (by decide +kernel)
theorem ch13p2:Segment (check step 12 lev12 lev13) 1536 2304:=(segMerge (segMerge ch13p2b12 (segMerge ch13p2b13 ch13p2b14)) (segMerge ch13p2b15 (segMerge ch13p2b16 ch13p2b17)))
end A5.Interval.Seven

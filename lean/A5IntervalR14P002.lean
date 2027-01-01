import A5IntervalData13
import A5IntervalData14
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch14p2b12:Segment (check step 13 lev13 lev14) 1536 1664:=segChecked (a:=1536) (c:=128) (by decide +kernel)
private theorem ch14p2b13:Segment (check step 13 lev13 lev14) 1664 1792:=segChecked (a:=1664) (c:=128) (by decide +kernel)
private theorem ch14p2b14:Segment (check step 13 lev13 lev14) 1792 1920:=segChecked (a:=1792) (c:=128) (by decide +kernel)
private theorem ch14p2b15:Segment (check step 13 lev13 lev14) 1920 2048:=segChecked (a:=1920) (c:=128) (by decide +kernel)
private theorem ch14p2b16:Segment (check step 13 lev13 lev14) 2048 2176:=segChecked (a:=2048) (c:=128) (by decide +kernel)
private theorem ch14p2b17:Segment (check step 13 lev13 lev14) 2176 2187:=segChecked (a:=2176) (c:=11) (by decide +kernel)
theorem ch14p2:Segment (check step 13 lev13 lev14) 1536 2187:=(segMerge (segMerge ch14p2b12 (segMerge ch14p2b13 ch14p2b14)) (segMerge ch14p2b15 (segMerge ch14p2b16 ch14p2b17)))
end A5.Interval.Seven

import A5IntervalData13
import A5IntervalData14
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch14p1b6:Segment (check step 13 lev13 lev14) 768 896:=segChecked (a:=768) (c:=128) (by decide +kernel)
private theorem ch14p1b7:Segment (check step 13 lev13 lev14) 896 1024:=segChecked (a:=896) (c:=128) (by decide +kernel)
private theorem ch14p1b8:Segment (check step 13 lev13 lev14) 1024 1152:=segChecked (a:=1024) (c:=128) (by decide +kernel)
private theorem ch14p1b9:Segment (check step 13 lev13 lev14) 1152 1280:=segChecked (a:=1152) (c:=128) (by decide +kernel)
private theorem ch14p1b10:Segment (check step 13 lev13 lev14) 1280 1408:=segChecked (a:=1280) (c:=128) (by decide +kernel)
private theorem ch14p1b11:Segment (check step 13 lev13 lev14) 1408 1536:=segChecked (a:=1408) (c:=128) (by decide +kernel)
theorem ch14p1:Segment (check step 13 lev13 lev14) 768 1536:=(segMerge (segMerge ch14p1b6 (segMerge ch14p1b7 ch14p1b8)) (segMerge ch14p1b9 (segMerge ch14p1b10 ch14p1b11)))
end A5.Interval.Seven

import A5IntervalData13
import A5IntervalData14
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch14p0b0:Segment (check step 13 lev13 lev14) 0 128:=segChecked (a:=0) (c:=128) (by decide +kernel)
private theorem ch14p0b1:Segment (check step 13 lev13 lev14) 128 256:=segChecked (a:=128) (c:=128) (by decide +kernel)
private theorem ch14p0b2:Segment (check step 13 lev13 lev14) 256 384:=segChecked (a:=256) (c:=128) (by decide +kernel)
private theorem ch14p0b3:Segment (check step 13 lev13 lev14) 384 512:=segChecked (a:=384) (c:=128) (by decide +kernel)
private theorem ch14p0b4:Segment (check step 13 lev13 lev14) 512 640:=segChecked (a:=512) (c:=128) (by decide +kernel)
private theorem ch14p0b5:Segment (check step 13 lev13 lev14) 640 768:=segChecked (a:=640) (c:=128) (by decide +kernel)
theorem ch14p0:Segment (check step 13 lev13 lev14) 0 768:=(segMerge (segMerge ch14p0b0 (segMerge ch14p0b1 ch14p0b2)) (segMerge ch14p0b3 (segMerge ch14p0b4 ch14p0b5)))
end A5.Interval.Seven

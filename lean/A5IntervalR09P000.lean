import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p0b0:Segment (check step 8 lev8 lev9) 0 128:=segChecked (a:=0) (c:=128) (by decide +kernel)
private theorem ch9p0b1:Segment (check step 8 lev8 lev9) 128 256:=segChecked (a:=128) (c:=128) (by decide +kernel)
private theorem ch9p0b2:Segment (check step 8 lev8 lev9) 256 384:=segChecked (a:=256) (c:=128) (by decide +kernel)
private theorem ch9p0b3:Segment (check step 8 lev8 lev9) 384 512:=segChecked (a:=384) (c:=128) (by decide +kernel)
private theorem ch9p0b4:Segment (check step 8 lev8 lev9) 512 640:=segChecked (a:=512) (c:=128) (by decide +kernel)
private theorem ch9p0b5:Segment (check step 8 lev8 lev9) 640 768:=segChecked (a:=640) (c:=128) (by decide +kernel)
theorem ch9p0:Segment (check step 8 lev8 lev9) 0 768:=(segMerge (segMerge ch9p0b0 (segMerge ch9p0b1 ch9p0b2)) (segMerge ch9p0b3 (segMerge ch9p0b4 ch9p0b5)))
end A5.Interval.Seven

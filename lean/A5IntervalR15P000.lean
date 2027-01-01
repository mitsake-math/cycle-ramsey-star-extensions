import A5IntervalData14
import A5IntervalData15
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch15p0b0:Segment (check step 14 lev14 lev15) 0 128:=segChecked (a:=0) (c:=128) (by decide +kernel)
private theorem ch15p0b1:Segment (check step 14 lev14 lev15) 128 256:=segChecked (a:=128) (c:=128) (by decide +kernel)
private theorem ch15p0b2:Segment (check step 14 lev14 lev15) 256 384:=segChecked (a:=256) (c:=128) (by decide +kernel)
private theorem ch15p0b3:Segment (check step 14 lev14 lev15) 384 512:=segChecked (a:=384) (c:=128) (by decide +kernel)
private theorem ch15p0b4:Segment (check step 14 lev14 lev15) 512 640:=segChecked (a:=512) (c:=128) (by decide +kernel)
private theorem ch15p0b5:Segment (check step 14 lev14 lev15) 640 729:=segChecked (a:=640) (c:=89) (by decide +kernel)
theorem ch15p0:Segment (check step 14 lev14 lev15) 0 729:=(segMerge (segMerge ch15p0b0 (segMerge ch15p0b1 ch15p0b2)) (segMerge ch15p0b3 (segMerge ch15p0b4 ch15p0b5)))
end A5.Interval.Seven

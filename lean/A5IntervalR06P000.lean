import A5IntervalData05
import A5IntervalData06
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch6p0b0:Segment (check step 5 lev5 lev6) 0 128:=segChecked (a:=0) (c:=128) (by decide +kernel)
private theorem ch6p0b1:Segment (check step 5 lev5 lev6) 128 256:=segChecked (a:=128) (c:=128) (by decide +kernel)
private theorem ch6p0b2:Segment (check step 5 lev5 lev6) 256 384:=segChecked (a:=256) (c:=128) (by decide +kernel)
private theorem ch6p0b3:Segment (check step 5 lev5 lev6) 384 512:=segChecked (a:=384) (c:=128) (by decide +kernel)
private theorem ch6p0b4:Segment (check step 5 lev5 lev6) 512 640:=segChecked (a:=512) (c:=128) (by decide +kernel)
private theorem ch6p0b5:Segment (check step 5 lev5 lev6) 640 768:=segChecked (a:=640) (c:=128) (by decide +kernel)
theorem ch6p0:Segment (check step 5 lev5 lev6) 0 768:=(segMerge (segMerge ch6p0b0 (segMerge ch6p0b1 ch6p0b2)) (segMerge ch6p0b3 (segMerge ch6p0b4 ch6p0b5)))
end A5.Interval.Seven

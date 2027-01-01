import A5IntervalData12
import A5IntervalData13
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch13p0b0:Segment (check step 12 lev12 lev13) 0 128:=segChecked (a:=0) (c:=128) (by decide +kernel)
private theorem ch13p0b1:Segment (check step 12 lev12 lev13) 128 256:=segChecked (a:=128) (c:=128) (by decide +kernel)
private theorem ch13p0b2:Segment (check step 12 lev12 lev13) 256 384:=segChecked (a:=256) (c:=128) (by decide +kernel)
private theorem ch13p0b3:Segment (check step 12 lev12 lev13) 384 512:=segChecked (a:=384) (c:=128) (by decide +kernel)
private theorem ch13p0b4:Segment (check step 12 lev12 lev13) 512 640:=segChecked (a:=512) (c:=128) (by decide +kernel)
private theorem ch13p0b5:Segment (check step 12 lev12 lev13) 640 768:=segChecked (a:=640) (c:=128) (by decide +kernel)
theorem ch13p0:Segment (check step 12 lev12 lev13) 0 768:=(segMerge (segMerge ch13p0b0 (segMerge ch13p0b1 ch13p0b2)) (segMerge ch13p0b3 (segMerge ch13p0b4 ch13p0b5)))
end A5.Interval.Seven

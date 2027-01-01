import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p0b0:Segment (check step 6 lev6 lev7) 0 128:=segChecked (a:=0) (c:=128) (by decide +kernel)
private theorem ch7p0b1:Segment (check step 6 lev6 lev7) 128 256:=segChecked (a:=128) (c:=128) (by decide +kernel)
private theorem ch7p0b2:Segment (check step 6 lev6 lev7) 256 384:=segChecked (a:=256) (c:=128) (by decide +kernel)
private theorem ch7p0b3:Segment (check step 6 lev6 lev7) 384 512:=segChecked (a:=384) (c:=128) (by decide +kernel)
private theorem ch7p0b4:Segment (check step 6 lev6 lev7) 512 640:=segChecked (a:=512) (c:=128) (by decide +kernel)
private theorem ch7p0b5:Segment (check step 6 lev6 lev7) 640 768:=segChecked (a:=640) (c:=128) (by decide +kernel)
theorem ch7p0:Segment (check step 6 lev6 lev7) 0 768:=(segMerge (segMerge ch7p0b0 (segMerge ch7p0b1 ch7p0b2)) (segMerge ch7p0b3 (segMerge ch7p0b4 ch7p0b5)))
end A5.Interval.Seven

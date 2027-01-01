import A5IntervalData02
import A5IntervalData03
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch3p0b0:Segment (check step 2 lev2 lev3) 0 128:=segChecked (a:=0) (c:=128) (by decide +kernel)
private theorem ch3p0b1:Segment (check step 2 lev2 lev3) 128 256:=segChecked (a:=128) (c:=128) (by decide +kernel)
private theorem ch3p0b2:Segment (check step 2 lev2 lev3) 256 384:=segChecked (a:=256) (c:=128) (by decide +kernel)
private theorem ch3p0b3:Segment (check step 2 lev2 lev3) 384 512:=segChecked (a:=384) (c:=128) (by decide +kernel)
private theorem ch3p0b4:Segment (check step 2 lev2 lev3) 512 588:=segChecked (a:=512) (c:=76) (by decide +kernel)
theorem ch3p0:Segment (check step 2 lev2 lev3) 0 588:=(segMerge (segMerge ch3p0b0 ch3p0b1) (segMerge ch3p0b2 (segMerge ch3p0b3 ch3p0b4)))
end A5.Interval.Seven

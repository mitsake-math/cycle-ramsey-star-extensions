import A5IntervalData03
import A5IntervalData04
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch4p0b0:Segment (check step 3 lev3 lev4) 0 128:=segChecked (a:=0) (c:=128) (by decide +kernel)
private theorem ch4p0b1:Segment (check step 3 lev3 lev4) 128 256:=segChecked (a:=128) (c:=128) (by decide +kernel)
private theorem ch4p0b2:Segment (check step 3 lev3 lev4) 256 384:=segChecked (a:=256) (c:=128) (by decide +kernel)
private theorem ch4p0b3:Segment (check step 3 lev3 lev4) 384 512:=segChecked (a:=384) (c:=128) (by decide +kernel)
private theorem ch4p0b4:Segment (check step 3 lev3 lev4) 512 640:=segChecked (a:=512) (c:=128) (by decide +kernel)
private theorem ch4p0b5:Segment (check step 3 lev3 lev4) 640 768:=segChecked (a:=640) (c:=128) (by decide +kernel)
theorem ch4p0:Segment (check step 3 lev3 lev4) 0 768:=(segMerge (segMerge ch4p0b0 (segMerge ch4p0b1 ch4p0b2)) (segMerge ch4p0b3 (segMerge ch4p0b4 ch4p0b5)))
end A5.Interval.Seven

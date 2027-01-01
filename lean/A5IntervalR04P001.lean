import A5IntervalData03
import A5IntervalData04
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch4p1b6:Segment (check step 3 lev3 lev4) 768 896:=segChecked (a:=768) (c:=128) (by decide +kernel)
private theorem ch4p1b7:Segment (check step 3 lev3 lev4) 896 1024:=segChecked (a:=896) (c:=128) (by decide +kernel)
private theorem ch4p1b8:Segment (check step 3 lev3 lev4) 1024 1152:=segChecked (a:=1024) (c:=128) (by decide +kernel)
private theorem ch4p1b9:Segment (check step 3 lev3 lev4) 1152 1280:=segChecked (a:=1152) (c:=128) (by decide +kernel)
private theorem ch4p1b10:Segment (check step 3 lev3 lev4) 1280 1408:=segChecked (a:=1280) (c:=128) (by decide +kernel)
private theorem ch4p1b11:Segment (check step 3 lev3 lev4) 1408 1536:=segChecked (a:=1408) (c:=128) (by decide +kernel)
theorem ch4p1:Segment (check step 3 lev3 lev4) 768 1536:=(segMerge (segMerge ch4p1b6 (segMerge ch4p1b7 ch4p1b8)) (segMerge ch4p1b9 (segMerge ch4p1b10 ch4p1b11)))
end A5.Interval.Seven

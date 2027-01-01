import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p1b6:Segment (check step 7 lev7 lev8) 768 896:=segChecked (a:=768) (c:=128) (by decide +kernel)
private theorem ch8p1b7:Segment (check step 7 lev7 lev8) 896 1024:=segChecked (a:=896) (c:=128) (by decide +kernel)
private theorem ch8p1b8:Segment (check step 7 lev7 lev8) 1024 1152:=segChecked (a:=1024) (c:=128) (by decide +kernel)
private theorem ch8p1b9:Segment (check step 7 lev7 lev8) 1152 1280:=segChecked (a:=1152) (c:=128) (by decide +kernel)
private theorem ch8p1b10:Segment (check step 7 lev7 lev8) 1280 1408:=segChecked (a:=1280) (c:=128) (by decide +kernel)
private theorem ch8p1b11:Segment (check step 7 lev7 lev8) 1408 1536:=segChecked (a:=1408) (c:=128) (by decide +kernel)
theorem ch8p1:Segment (check step 7 lev7 lev8) 768 1536:=(segMerge (segMerge ch8p1b6 (segMerge ch8p1b7 ch8p1b8)) (segMerge ch8p1b9 (segMerge ch8p1b10 ch8p1b11)))
end A5.Interval.Seven

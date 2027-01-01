import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p1b6:Segment (check step 9 lev9 lev10) 768 896:=segChecked (a:=768) (c:=128) (by decide +kernel)
private theorem ch10p1b7:Segment (check step 9 lev9 lev10) 896 1024:=segChecked (a:=896) (c:=128) (by decide +kernel)
private theorem ch10p1b8:Segment (check step 9 lev9 lev10) 1024 1152:=segChecked (a:=1024) (c:=128) (by decide +kernel)
private theorem ch10p1b9:Segment (check step 9 lev9 lev10) 1152 1280:=segChecked (a:=1152) (c:=128) (by decide +kernel)
private theorem ch10p1b10:Segment (check step 9 lev9 lev10) 1280 1408:=segChecked (a:=1280) (c:=128) (by decide +kernel)
private theorem ch10p1b11:Segment (check step 9 lev9 lev10) 1408 1536:=segChecked (a:=1408) (c:=128) (by decide +kernel)
theorem ch10p1:Segment (check step 9 lev9 lev10) 768 1536:=(segMerge (segMerge ch10p1b6 (segMerge ch10p1b7 ch10p1b8)) (segMerge ch10p1b9 (segMerge ch10p1b10 ch10p1b11)))
end A5.Interval.Seven

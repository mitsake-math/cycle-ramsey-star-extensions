import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p65b390:Segment (check step 7 lev7 lev8) 49920 50048:=segChecked (a:=49920) (c:=128) (by decide +kernel)
private theorem ch8p65b391:Segment (check step 7 lev7 lev8) 50048 50176:=segChecked (a:=50048) (c:=128) (by decide +kernel)
private theorem ch8p65b392:Segment (check step 7 lev7 lev8) 50176 50304:=segChecked (a:=50176) (c:=128) (by decide +kernel)
private theorem ch8p65b393:Segment (check step 7 lev7 lev8) 50304 50432:=segChecked (a:=50304) (c:=128) (by decide +kernel)
private theorem ch8p65b394:Segment (check step 7 lev7 lev8) 50432 50560:=segChecked (a:=50432) (c:=128) (by decide +kernel)
private theorem ch8p65b395:Segment (check step 7 lev7 lev8) 50560 50688:=segChecked (a:=50560) (c:=128) (by decide +kernel)
theorem ch8p65:Segment (check step 7 lev7 lev8) 49920 50688:=(segMerge (segMerge ch8p65b390 (segMerge ch8p65b391 ch8p65b392)) (segMerge ch8p65b393 (segMerge ch8p65b394 ch8p65b395)))
end A5.Interval.Seven

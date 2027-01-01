import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p65b390:Segment (check step 6 lev6 lev7) 49920 50048:=segChecked (a:=49920) (c:=128) (by decide +kernel)
private theorem ch7p65b391:Segment (check step 6 lev6 lev7) 50048 50176:=segChecked (a:=50048) (c:=128) (by decide +kernel)
private theorem ch7p65b392:Segment (check step 6 lev6 lev7) 50176 50304:=segChecked (a:=50176) (c:=128) (by decide +kernel)
private theorem ch7p65b393:Segment (check step 6 lev6 lev7) 50304 50432:=segChecked (a:=50304) (c:=128) (by decide +kernel)
private theorem ch7p65b394:Segment (check step 6 lev6 lev7) 50432 50560:=segChecked (a:=50432) (c:=128) (by decide +kernel)
private theorem ch7p65b395:Segment (check step 6 lev6 lev7) 50560 50688:=segChecked (a:=50560) (c:=128) (by decide +kernel)
theorem ch7p65:Segment (check step 6 lev6 lev7) 49920 50688:=(segMerge (segMerge ch7p65b390 (segMerge ch7p65b391 ch7p65b392)) (segMerge ch7p65b393 (segMerge ch7p65b394 ch7p65b395)))
end A5.Interval.Seven

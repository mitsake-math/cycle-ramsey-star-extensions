import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p87b522:Segment (check step 8 lev8 lev9) 66816 66944:=segChecked (a:=66816) (c:=128) (by decide +kernel)
private theorem ch9p87b523:Segment (check step 8 lev8 lev9) 66944 67072:=segChecked (a:=66944) (c:=128) (by decide +kernel)
private theorem ch9p87b524:Segment (check step 8 lev8 lev9) 67072 67200:=segChecked (a:=67072) (c:=128) (by decide +kernel)
private theorem ch9p87b525:Segment (check step 8 lev8 lev9) 67200 67328:=segChecked (a:=67200) (c:=128) (by decide +kernel)
private theorem ch9p87b526:Segment (check step 8 lev8 lev9) 67328 67456:=segChecked (a:=67328) (c:=128) (by decide +kernel)
private theorem ch9p87b527:Segment (check step 8 lev8 lev9) 67456 67584:=segChecked (a:=67456) (c:=128) (by decide +kernel)
theorem ch9p87:Segment (check step 8 lev8 lev9) 66816 67584:=(segMerge (segMerge ch9p87b522 (segMerge ch9p87b523 ch9p87b524)) (segMerge ch9p87b525 (segMerge ch9p87b526 ch9p87b527)))
end A5.Interval.Seven

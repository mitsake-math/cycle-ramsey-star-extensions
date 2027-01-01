import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p87b522:Segment (check step 7 lev7 lev8) 66816 66944:=segChecked (a:=66816) (c:=128) (by decide +kernel)
private theorem ch8p87b523:Segment (check step 7 lev7 lev8) 66944 67072:=segChecked (a:=66944) (c:=128) (by decide +kernel)
private theorem ch8p87b524:Segment (check step 7 lev7 lev8) 67072 67200:=segChecked (a:=67072) (c:=128) (by decide +kernel)
private theorem ch8p87b525:Segment (check step 7 lev7 lev8) 67200 67328:=segChecked (a:=67200) (c:=128) (by decide +kernel)
private theorem ch8p87b526:Segment (check step 7 lev7 lev8) 67328 67456:=segChecked (a:=67328) (c:=128) (by decide +kernel)
private theorem ch8p87b527:Segment (check step 7 lev7 lev8) 67456 67584:=segChecked (a:=67456) (c:=128) (by decide +kernel)
theorem ch8p87:Segment (check step 7 lev7 lev8) 66816 67584:=(segMerge (segMerge ch8p87b522 (segMerge ch8p87b523 ch8p87b524)) (segMerge ch8p87b525 (segMerge ch8p87b526 ch8p87b527)))
end A5.Interval.Seven

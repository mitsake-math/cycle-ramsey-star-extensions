import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p77b462:Segment (check step 7 lev7 lev8) 59136 59264:=segChecked (a:=59136) (c:=128) (by decide +kernel)
private theorem ch8p77b463:Segment (check step 7 lev7 lev8) 59264 59392:=segChecked (a:=59264) (c:=128) (by decide +kernel)
private theorem ch8p77b464:Segment (check step 7 lev7 lev8) 59392 59520:=segChecked (a:=59392) (c:=128) (by decide +kernel)
private theorem ch8p77b465:Segment (check step 7 lev7 lev8) 59520 59648:=segChecked (a:=59520) (c:=128) (by decide +kernel)
private theorem ch8p77b466:Segment (check step 7 lev7 lev8) 59648 59776:=segChecked (a:=59648) (c:=128) (by decide +kernel)
private theorem ch8p77b467:Segment (check step 7 lev7 lev8) 59776 59904:=segChecked (a:=59776) (c:=128) (by decide +kernel)
theorem ch8p77:Segment (check step 7 lev7 lev8) 59136 59904:=(segMerge (segMerge ch8p77b462 (segMerge ch8p77b463 ch8p77b464)) (segMerge ch8p77b465 (segMerge ch8p77b466 ch8p77b467)))
end A5.Interval.Seven

import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p77b462:Segment (check step 8 lev8 lev9) 59136 59264:=segChecked (a:=59136) (c:=128) (by decide +kernel)
private theorem ch9p77b463:Segment (check step 8 lev8 lev9) 59264 59392:=segChecked (a:=59264) (c:=128) (by decide +kernel)
private theorem ch9p77b464:Segment (check step 8 lev8 lev9) 59392 59520:=segChecked (a:=59392) (c:=128) (by decide +kernel)
private theorem ch9p77b465:Segment (check step 8 lev8 lev9) 59520 59648:=segChecked (a:=59520) (c:=128) (by decide +kernel)
private theorem ch9p77b466:Segment (check step 8 lev8 lev9) 59648 59776:=segChecked (a:=59648) (c:=128) (by decide +kernel)
private theorem ch9p77b467:Segment (check step 8 lev8 lev9) 59776 59904:=segChecked (a:=59776) (c:=128) (by decide +kernel)
theorem ch9p77:Segment (check step 8 lev8 lev9) 59136 59904:=(segMerge (segMerge ch9p77b462 (segMerge ch9p77b463 ch9p77b464)) (segMerge ch9p77b465 (segMerge ch9p77b466 ch9p77b467)))
end A5.Interval.Seven

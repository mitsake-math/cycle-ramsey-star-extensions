import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p76b456:Segment (check step 8 lev8 lev9) 58368 58496:=segChecked (a:=58368) (c:=128) (by decide +kernel)
private theorem ch9p76b457:Segment (check step 8 lev8 lev9) 58496 58624:=segChecked (a:=58496) (c:=128) (by decide +kernel)
private theorem ch9p76b458:Segment (check step 8 lev8 lev9) 58624 58752:=segChecked (a:=58624) (c:=128) (by decide +kernel)
private theorem ch9p76b459:Segment (check step 8 lev8 lev9) 58752 58880:=segChecked (a:=58752) (c:=128) (by decide +kernel)
private theorem ch9p76b460:Segment (check step 8 lev8 lev9) 58880 59008:=segChecked (a:=58880) (c:=128) (by decide +kernel)
private theorem ch9p76b461:Segment (check step 8 lev8 lev9) 59008 59136:=segChecked (a:=59008) (c:=128) (by decide +kernel)
theorem ch9p76:Segment (check step 8 lev8 lev9) 58368 59136:=(segMerge (segMerge ch9p76b456 (segMerge ch9p76b457 ch9p76b458)) (segMerge ch9p76b459 (segMerge ch9p76b460 ch9p76b461)))
end A5.Interval.Seven

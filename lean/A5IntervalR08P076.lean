import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p76b456:Segment (check step 7 lev7 lev8) 58368 58496:=segChecked (a:=58368) (c:=128) (by decide +kernel)
private theorem ch8p76b457:Segment (check step 7 lev7 lev8) 58496 58624:=segChecked (a:=58496) (c:=128) (by decide +kernel)
private theorem ch8p76b458:Segment (check step 7 lev7 lev8) 58624 58752:=segChecked (a:=58624) (c:=128) (by decide +kernel)
private theorem ch8p76b459:Segment (check step 7 lev7 lev8) 58752 58880:=segChecked (a:=58752) (c:=128) (by decide +kernel)
private theorem ch8p76b460:Segment (check step 7 lev7 lev8) 58880 59008:=segChecked (a:=58880) (c:=128) (by decide +kernel)
private theorem ch8p76b461:Segment (check step 7 lev7 lev8) 59008 59136:=segChecked (a:=59008) (c:=128) (by decide +kernel)
theorem ch8p76:Segment (check step 7 lev7 lev8) 58368 59136:=(segMerge (segMerge ch8p76b456 (segMerge ch8p76b457 ch8p76b458)) (segMerge ch8p76b459 (segMerge ch8p76b460 ch8p76b461)))
end A5.Interval.Seven

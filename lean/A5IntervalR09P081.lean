import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p81b486:Segment (check step 8 lev8 lev9) 62208 62336:=segChecked (a:=62208) (c:=128) (by decide +kernel)
private theorem ch9p81b487:Segment (check step 8 lev8 lev9) 62336 62464:=segChecked (a:=62336) (c:=128) (by decide +kernel)
private theorem ch9p81b488:Segment (check step 8 lev8 lev9) 62464 62592:=segChecked (a:=62464) (c:=128) (by decide +kernel)
private theorem ch9p81b489:Segment (check step 8 lev8 lev9) 62592 62720:=segChecked (a:=62592) (c:=128) (by decide +kernel)
private theorem ch9p81b490:Segment (check step 8 lev8 lev9) 62720 62848:=segChecked (a:=62720) (c:=128) (by decide +kernel)
private theorem ch9p81b491:Segment (check step 8 lev8 lev9) 62848 62976:=segChecked (a:=62848) (c:=128) (by decide +kernel)
theorem ch9p81:Segment (check step 8 lev8 lev9) 62208 62976:=(segMerge (segMerge ch9p81b486 (segMerge ch9p81b487 ch9p81b488)) (segMerge ch9p81b489 (segMerge ch9p81b490 ch9p81b491)))
end A5.Interval.Seven

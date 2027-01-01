import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p81b486:Segment (check step 7 lev7 lev8) 62208 62336:=segChecked (a:=62208) (c:=128) (by decide +kernel)
private theorem ch8p81b487:Segment (check step 7 lev7 lev8) 62336 62464:=segChecked (a:=62336) (c:=128) (by decide +kernel)
private theorem ch8p81b488:Segment (check step 7 lev7 lev8) 62464 62592:=segChecked (a:=62464) (c:=128) (by decide +kernel)
private theorem ch8p81b489:Segment (check step 7 lev7 lev8) 62592 62720:=segChecked (a:=62592) (c:=128) (by decide +kernel)
private theorem ch8p81b490:Segment (check step 7 lev7 lev8) 62720 62848:=segChecked (a:=62720) (c:=128) (by decide +kernel)
private theorem ch8p81b491:Segment (check step 7 lev7 lev8) 62848 62976:=segChecked (a:=62848) (c:=128) (by decide +kernel)
theorem ch8p81:Segment (check step 7 lev7 lev8) 62208 62976:=(segMerge (segMerge ch8p81b486 (segMerge ch8p81b487 ch8p81b488)) (segMerge ch8p81b489 (segMerge ch8p81b490 ch8p81b491)))
end A5.Interval.Seven

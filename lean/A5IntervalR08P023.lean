import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p23b138:Segment (check step 7 lev7 lev8) 17664 17792:=segChecked (a:=17664) (c:=128) (by decide +kernel)
private theorem ch8p23b139:Segment (check step 7 lev7 lev8) 17792 17920:=segChecked (a:=17792) (c:=128) (by decide +kernel)
private theorem ch8p23b140:Segment (check step 7 lev7 lev8) 17920 18048:=segChecked (a:=17920) (c:=128) (by decide +kernel)
private theorem ch8p23b141:Segment (check step 7 lev7 lev8) 18048 18176:=segChecked (a:=18048) (c:=128) (by decide +kernel)
private theorem ch8p23b142:Segment (check step 7 lev7 lev8) 18176 18304:=segChecked (a:=18176) (c:=128) (by decide +kernel)
private theorem ch8p23b143:Segment (check step 7 lev7 lev8) 18304 18432:=segChecked (a:=18304) (c:=128) (by decide +kernel)
theorem ch8p23:Segment (check step 7 lev7 lev8) 17664 18432:=(segMerge (segMerge ch8p23b138 (segMerge ch8p23b139 ch8p23b140)) (segMerge ch8p23b141 (segMerge ch8p23b142 ch8p23b143)))
end A5.Interval.Seven

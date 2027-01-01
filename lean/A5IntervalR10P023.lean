import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p23b138:Segment (check step 9 lev9 lev10) 17664 17792:=segChecked (a:=17664) (c:=128) (by decide +kernel)
private theorem ch10p23b139:Segment (check step 9 lev9 lev10) 17792 17920:=segChecked (a:=17792) (c:=128) (by decide +kernel)
private theorem ch10p23b140:Segment (check step 9 lev9 lev10) 17920 18048:=segChecked (a:=17920) (c:=128) (by decide +kernel)
private theorem ch10p23b141:Segment (check step 9 lev9 lev10) 18048 18176:=segChecked (a:=18048) (c:=128) (by decide +kernel)
private theorem ch10p23b142:Segment (check step 9 lev9 lev10) 18176 18304:=segChecked (a:=18176) (c:=128) (by decide +kernel)
private theorem ch10p23b143:Segment (check step 9 lev9 lev10) 18304 18432:=segChecked (a:=18304) (c:=128) (by decide +kernel)
theorem ch10p23:Segment (check step 9 lev9 lev10) 17664 18432:=(segMerge (segMerge ch10p23b138 (segMerge ch10p23b139 ch10p23b140)) (segMerge ch10p23b141 (segMerge ch10p23b142 ch10p23b143)))
end A5.Interval.Seven

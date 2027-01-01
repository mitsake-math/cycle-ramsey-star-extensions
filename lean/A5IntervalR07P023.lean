import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p23b138:Segment (check step 6 lev6 lev7) 17664 17792:=segChecked (a:=17664) (c:=128) (by decide +kernel)
private theorem ch7p23b139:Segment (check step 6 lev6 lev7) 17792 17920:=segChecked (a:=17792) (c:=128) (by decide +kernel)
private theorem ch7p23b140:Segment (check step 6 lev6 lev7) 17920 18048:=segChecked (a:=17920) (c:=128) (by decide +kernel)
private theorem ch7p23b141:Segment (check step 6 lev6 lev7) 18048 18176:=segChecked (a:=18048) (c:=128) (by decide +kernel)
private theorem ch7p23b142:Segment (check step 6 lev6 lev7) 18176 18304:=segChecked (a:=18176) (c:=128) (by decide +kernel)
private theorem ch7p23b143:Segment (check step 6 lev6 lev7) 18304 18432:=segChecked (a:=18304) (c:=128) (by decide +kernel)
theorem ch7p23:Segment (check step 6 lev6 lev7) 17664 18432:=(segMerge (segMerge ch7p23b138 (segMerge ch7p23b139 ch7p23b140)) (segMerge ch7p23b141 (segMerge ch7p23b142 ch7p23b143)))
end A5.Interval.Seven

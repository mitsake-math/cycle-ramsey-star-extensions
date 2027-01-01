import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p23b138:Segment (check step 10 lev10 lev11) 17664 17792:=segChecked (a:=17664) (c:=128) (by decide +kernel)
private theorem ch11p23b139:Segment (check step 10 lev10 lev11) 17792 17920:=segChecked (a:=17792) (c:=128) (by decide +kernel)
private theorem ch11p23b140:Segment (check step 10 lev10 lev11) 17920 18048:=segChecked (a:=17920) (c:=128) (by decide +kernel)
private theorem ch11p23b141:Segment (check step 10 lev10 lev11) 18048 18176:=segChecked (a:=18048) (c:=128) (by decide +kernel)
private theorem ch11p23b142:Segment (check step 10 lev10 lev11) 18176 18304:=segChecked (a:=18176) (c:=128) (by decide +kernel)
private theorem ch11p23b143:Segment (check step 10 lev10 lev11) 18304 18432:=segChecked (a:=18304) (c:=128) (by decide +kernel)
theorem ch11p23:Segment (check step 10 lev10 lev11) 17664 18432:=(segMerge (segMerge ch11p23b138 (segMerge ch11p23b139 ch11p23b140)) (segMerge ch11p23b141 (segMerge ch11p23b142 ch11p23b143)))
end A5.Interval.Seven

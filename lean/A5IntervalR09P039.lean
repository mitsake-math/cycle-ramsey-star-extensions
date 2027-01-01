import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p39b234:Segment (check step 8 lev8 lev9) 29952 30080:=segChecked (a:=29952) (c:=128) (by decide +kernel)
private theorem ch9p39b235:Segment (check step 8 lev8 lev9) 30080 30208:=segChecked (a:=30080) (c:=128) (by decide +kernel)
private theorem ch9p39b236:Segment (check step 8 lev8 lev9) 30208 30336:=segChecked (a:=30208) (c:=128) (by decide +kernel)
private theorem ch9p39b237:Segment (check step 8 lev8 lev9) 30336 30464:=segChecked (a:=30336) (c:=128) (by decide +kernel)
private theorem ch9p39b238:Segment (check step 8 lev8 lev9) 30464 30592:=segChecked (a:=30464) (c:=128) (by decide +kernel)
private theorem ch9p39b239:Segment (check step 8 lev8 lev9) 30592 30720:=segChecked (a:=30592) (c:=128) (by decide +kernel)
theorem ch9p39:Segment (check step 8 lev8 lev9) 29952 30720:=(segMerge (segMerge ch9p39b234 (segMerge ch9p39b235 ch9p39b236)) (segMerge ch9p39b237 (segMerge ch9p39b238 ch9p39b239)))
end A5.Interval.Seven

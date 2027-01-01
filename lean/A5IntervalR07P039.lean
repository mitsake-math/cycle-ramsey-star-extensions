import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p39b234:Segment (check step 6 lev6 lev7) 29952 30080:=segChecked (a:=29952) (c:=128) (by decide +kernel)
private theorem ch7p39b235:Segment (check step 6 lev6 lev7) 30080 30208:=segChecked (a:=30080) (c:=128) (by decide +kernel)
private theorem ch7p39b236:Segment (check step 6 lev6 lev7) 30208 30336:=segChecked (a:=30208) (c:=128) (by decide +kernel)
private theorem ch7p39b237:Segment (check step 6 lev6 lev7) 30336 30464:=segChecked (a:=30336) (c:=128) (by decide +kernel)
private theorem ch7p39b238:Segment (check step 6 lev6 lev7) 30464 30592:=segChecked (a:=30464) (c:=128) (by decide +kernel)
private theorem ch7p39b239:Segment (check step 6 lev6 lev7) 30592 30720:=segChecked (a:=30592) (c:=128) (by decide +kernel)
theorem ch7p39:Segment (check step 6 lev6 lev7) 29952 30720:=(segMerge (segMerge ch7p39b234 (segMerge ch7p39b235 ch7p39b236)) (segMerge ch7p39b237 (segMerge ch7p39b238 ch7p39b239)))
end A5.Interval.Seven

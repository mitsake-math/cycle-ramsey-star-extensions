import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p45b270:Segment (check step 9 lev9 lev10) 34560 34688:=segChecked (a:=34560) (c:=128) (by decide +kernel)
private theorem ch10p45b271:Segment (check step 9 lev9 lev10) 34688 34816:=segChecked (a:=34688) (c:=128) (by decide +kernel)
private theorem ch10p45b272:Segment (check step 9 lev9 lev10) 34816 34944:=segChecked (a:=34816) (c:=128) (by decide +kernel)
private theorem ch10p45b273:Segment (check step 9 lev9 lev10) 34944 35072:=segChecked (a:=34944) (c:=128) (by decide +kernel)
private theorem ch10p45b274:Segment (check step 9 lev9 lev10) 35072 35200:=segChecked (a:=35072) (c:=128) (by decide +kernel)
private theorem ch10p45b275:Segment (check step 9 lev9 lev10) 35200 35328:=segChecked (a:=35200) (c:=128) (by decide +kernel)
theorem ch10p45:Segment (check step 9 lev9 lev10) 34560 35328:=(segMerge (segMerge ch10p45b270 (segMerge ch10p45b271 ch10p45b272)) (segMerge ch10p45b273 (segMerge ch10p45b274 ch10p45b275)))
end A5.Interval.Seven

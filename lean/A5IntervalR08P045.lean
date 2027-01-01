import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p45b270:Segment (check step 7 lev7 lev8) 34560 34688:=segChecked (a:=34560) (c:=128) (by decide +kernel)
private theorem ch8p45b271:Segment (check step 7 lev7 lev8) 34688 34816:=segChecked (a:=34688) (c:=128) (by decide +kernel)
private theorem ch8p45b272:Segment (check step 7 lev7 lev8) 34816 34944:=segChecked (a:=34816) (c:=128) (by decide +kernel)
private theorem ch8p45b273:Segment (check step 7 lev7 lev8) 34944 35072:=segChecked (a:=34944) (c:=128) (by decide +kernel)
private theorem ch8p45b274:Segment (check step 7 lev7 lev8) 35072 35200:=segChecked (a:=35072) (c:=128) (by decide +kernel)
private theorem ch8p45b275:Segment (check step 7 lev7 lev8) 35200 35328:=segChecked (a:=35200) (c:=128) (by decide +kernel)
theorem ch8p45:Segment (check step 7 lev7 lev8) 34560 35328:=(segMerge (segMerge ch8p45b270 (segMerge ch8p45b271 ch8p45b272)) (segMerge ch8p45b273 (segMerge ch8p45b274 ch8p45b275)))
end A5.Interval.Seven

import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p49b294:Segment (check step 7 lev7 lev8) 37632 37760:=segChecked (a:=37632) (c:=128) (by decide +kernel)
private theorem ch8p49b295:Segment (check step 7 lev7 lev8) 37760 37888:=segChecked (a:=37760) (c:=128) (by decide +kernel)
private theorem ch8p49b296:Segment (check step 7 lev7 lev8) 37888 38016:=segChecked (a:=37888) (c:=128) (by decide +kernel)
private theorem ch8p49b297:Segment (check step 7 lev7 lev8) 38016 38144:=segChecked (a:=38016) (c:=128) (by decide +kernel)
private theorem ch8p49b298:Segment (check step 7 lev7 lev8) 38144 38272:=segChecked (a:=38144) (c:=128) (by decide +kernel)
private theorem ch8p49b299:Segment (check step 7 lev7 lev8) 38272 38400:=segChecked (a:=38272) (c:=128) (by decide +kernel)
theorem ch8p49:Segment (check step 7 lev7 lev8) 37632 38400:=(segMerge (segMerge ch8p49b294 (segMerge ch8p49b295 ch8p49b296)) (segMerge ch8p49b297 (segMerge ch8p49b298 ch8p49b299)))
end A5.Interval.Seven

import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p49b294:Segment (check step 9 lev9 lev10) 37632 37760:=segChecked (a:=37632) (c:=128) (by decide +kernel)
private theorem ch10p49b295:Segment (check step 9 lev9 lev10) 37760 37888:=segChecked (a:=37760) (c:=128) (by decide +kernel)
private theorem ch10p49b296:Segment (check step 9 lev9 lev10) 37888 38016:=segChecked (a:=37888) (c:=128) (by decide +kernel)
private theorem ch10p49b297:Segment (check step 9 lev9 lev10) 38016 38144:=segChecked (a:=38016) (c:=128) (by decide +kernel)
private theorem ch10p49b298:Segment (check step 9 lev9 lev10) 38144 38272:=segChecked (a:=38144) (c:=128) (by decide +kernel)
private theorem ch10p49b299:Segment (check step 9 lev9 lev10) 38272 38400:=segChecked (a:=38272) (c:=128) (by decide +kernel)
theorem ch10p49:Segment (check step 9 lev9 lev10) 37632 38400:=(segMerge (segMerge ch10p49b294 (segMerge ch10p49b295 ch10p49b296)) (segMerge ch10p49b297 (segMerge ch10p49b298 ch10p49b299)))
end A5.Interval.Seven

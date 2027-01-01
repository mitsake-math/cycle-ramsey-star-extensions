import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p49b294:Segment (check step 10 lev10 lev11) 37632 37760:=segChecked (a:=37632) (c:=128) (by decide +kernel)
private theorem ch11p49b295:Segment (check step 10 lev10 lev11) 37760 37888:=segChecked (a:=37760) (c:=128) (by decide +kernel)
private theorem ch11p49b296:Segment (check step 10 lev10 lev11) 37888 38016:=segChecked (a:=37888) (c:=128) (by decide +kernel)
private theorem ch11p49b297:Segment (check step 10 lev10 lev11) 38016 38144:=segChecked (a:=38016) (c:=128) (by decide +kernel)
private theorem ch11p49b298:Segment (check step 10 lev10 lev11) 38144 38272:=segChecked (a:=38144) (c:=128) (by decide +kernel)
private theorem ch11p49b299:Segment (check step 10 lev10 lev11) 38272 38400:=segChecked (a:=38272) (c:=128) (by decide +kernel)
theorem ch11p49:Segment (check step 10 lev10 lev11) 37632 38400:=(segMerge (segMerge ch11p49b294 (segMerge ch11p49b295 ch11p49b296)) (segMerge ch11p49b297 (segMerge ch11p49b298 ch11p49b299)))
end A5.Interval.Seven

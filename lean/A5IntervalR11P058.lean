import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p58b348:Segment (check step 10 lev10 lev11) 44544 44672:=segChecked (a:=44544) (c:=128) (by decide +kernel)
private theorem ch11p58b349:Segment (check step 10 lev10 lev11) 44672 44800:=segChecked (a:=44672) (c:=128) (by decide +kernel)
private theorem ch11p58b350:Segment (check step 10 lev10 lev11) 44800 44928:=segChecked (a:=44800) (c:=128) (by decide +kernel)
private theorem ch11p58b351:Segment (check step 10 lev10 lev11) 44928 45056:=segChecked (a:=44928) (c:=128) (by decide +kernel)
private theorem ch11p58b352:Segment (check step 10 lev10 lev11) 45056 45184:=segChecked (a:=45056) (c:=128) (by decide +kernel)
private theorem ch11p58b353:Segment (check step 10 lev10 lev11) 45184 45312:=segChecked (a:=45184) (c:=128) (by decide +kernel)
theorem ch11p58:Segment (check step 10 lev10 lev11) 44544 45312:=(segMerge (segMerge ch11p58b348 (segMerge ch11p58b349 ch11p58b350)) (segMerge ch11p58b351 (segMerge ch11p58b352 ch11p58b353)))
end A5.Interval.Seven

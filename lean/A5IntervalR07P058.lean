import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p58b348:Segment (check step 6 lev6 lev7) 44544 44672:=segChecked (a:=44544) (c:=128) (by decide +kernel)
private theorem ch7p58b349:Segment (check step 6 lev6 lev7) 44672 44800:=segChecked (a:=44672) (c:=128) (by decide +kernel)
private theorem ch7p58b350:Segment (check step 6 lev6 lev7) 44800 44928:=segChecked (a:=44800) (c:=128) (by decide +kernel)
private theorem ch7p58b351:Segment (check step 6 lev6 lev7) 44928 45056:=segChecked (a:=44928) (c:=128) (by decide +kernel)
private theorem ch7p58b352:Segment (check step 6 lev6 lev7) 45056 45184:=segChecked (a:=45056) (c:=128) (by decide +kernel)
private theorem ch7p58b353:Segment (check step 6 lev6 lev7) 45184 45312:=segChecked (a:=45184) (c:=128) (by decide +kernel)
theorem ch7p58:Segment (check step 6 lev6 lev7) 44544 45312:=(segMerge (segMerge ch7p58b348 (segMerge ch7p58b349 ch7p58b350)) (segMerge ch7p58b351 (segMerge ch7p58b352 ch7p58b353)))
end A5.Interval.Seven

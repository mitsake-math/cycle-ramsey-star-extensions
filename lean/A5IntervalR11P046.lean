import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p46b276:Segment (check step 10 lev10 lev11) 35328 35456:=segChecked (a:=35328) (c:=128) (by decide +kernel)
private theorem ch11p46b277:Segment (check step 10 lev10 lev11) 35456 35584:=segChecked (a:=35456) (c:=128) (by decide +kernel)
private theorem ch11p46b278:Segment (check step 10 lev10 lev11) 35584 35712:=segChecked (a:=35584) (c:=128) (by decide +kernel)
private theorem ch11p46b279:Segment (check step 10 lev10 lev11) 35712 35840:=segChecked (a:=35712) (c:=128) (by decide +kernel)
private theorem ch11p46b280:Segment (check step 10 lev10 lev11) 35840 35968:=segChecked (a:=35840) (c:=128) (by decide +kernel)
private theorem ch11p46b281:Segment (check step 10 lev10 lev11) 35968 36096:=segChecked (a:=35968) (c:=128) (by decide +kernel)
theorem ch11p46:Segment (check step 10 lev10 lev11) 35328 36096:=(segMerge (segMerge ch11p46b276 (segMerge ch11p46b277 ch11p46b278)) (segMerge ch11p46b279 (segMerge ch11p46b280 ch11p46b281)))
end A5.Interval.Seven

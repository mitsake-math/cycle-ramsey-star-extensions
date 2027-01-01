import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p46b276:Segment (check step 8 lev8 lev9) 35328 35456:=segChecked (a:=35328) (c:=128) (by decide +kernel)
private theorem ch9p46b277:Segment (check step 8 lev8 lev9) 35456 35584:=segChecked (a:=35456) (c:=128) (by decide +kernel)
private theorem ch9p46b278:Segment (check step 8 lev8 lev9) 35584 35712:=segChecked (a:=35584) (c:=128) (by decide +kernel)
private theorem ch9p46b279:Segment (check step 8 lev8 lev9) 35712 35840:=segChecked (a:=35712) (c:=128) (by decide +kernel)
private theorem ch9p46b280:Segment (check step 8 lev8 lev9) 35840 35968:=segChecked (a:=35840) (c:=128) (by decide +kernel)
private theorem ch9p46b281:Segment (check step 8 lev8 lev9) 35968 36096:=segChecked (a:=35968) (c:=128) (by decide +kernel)
theorem ch9p46:Segment (check step 8 lev8 lev9) 35328 36096:=(segMerge (segMerge ch9p46b276 (segMerge ch9p46b277 ch9p46b278)) (segMerge ch9p46b279 (segMerge ch9p46b280 ch9p46b281)))
end A5.Interval.Seven

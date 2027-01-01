import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p79b474:Segment (check step 8 lev8 lev9) 60672 60800:=segChecked (a:=60672) (c:=128) (by decide +kernel)
private theorem ch9p79b475:Segment (check step 8 lev8 lev9) 60800 60928:=segChecked (a:=60800) (c:=128) (by decide +kernel)
private theorem ch9p79b476:Segment (check step 8 lev8 lev9) 60928 61056:=segChecked (a:=60928) (c:=128) (by decide +kernel)
private theorem ch9p79b477:Segment (check step 8 lev8 lev9) 61056 61184:=segChecked (a:=61056) (c:=128) (by decide +kernel)
private theorem ch9p79b478:Segment (check step 8 lev8 lev9) 61184 61312:=segChecked (a:=61184) (c:=128) (by decide +kernel)
private theorem ch9p79b479:Segment (check step 8 lev8 lev9) 61312 61440:=segChecked (a:=61312) (c:=128) (by decide +kernel)
theorem ch9p79:Segment (check step 8 lev8 lev9) 60672 61440:=(segMerge (segMerge ch9p79b474 (segMerge ch9p79b475 ch9p79b476)) (segMerge ch9p79b477 (segMerge ch9p79b478 ch9p79b479)))
end A5.Interval.Seven

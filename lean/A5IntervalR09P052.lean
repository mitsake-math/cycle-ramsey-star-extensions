import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p52b312:Segment (check step 8 lev8 lev9) 39936 40064:=segChecked (a:=39936) (c:=128) (by decide +kernel)
private theorem ch9p52b313:Segment (check step 8 lev8 lev9) 40064 40192:=segChecked (a:=40064) (c:=128) (by decide +kernel)
private theorem ch9p52b314:Segment (check step 8 lev8 lev9) 40192 40320:=segChecked (a:=40192) (c:=128) (by decide +kernel)
private theorem ch9p52b315:Segment (check step 8 lev8 lev9) 40320 40448:=segChecked (a:=40320) (c:=128) (by decide +kernel)
private theorem ch9p52b316:Segment (check step 8 lev8 lev9) 40448 40576:=segChecked (a:=40448) (c:=128) (by decide +kernel)
private theorem ch9p52b317:Segment (check step 8 lev8 lev9) 40576 40704:=segChecked (a:=40576) (c:=128) (by decide +kernel)
theorem ch9p52:Segment (check step 8 lev8 lev9) 39936 40704:=(segMerge (segMerge ch9p52b312 (segMerge ch9p52b313 ch9p52b314)) (segMerge ch9p52b315 (segMerge ch9p52b316 ch9p52b317)))
end A5.Interval.Seven

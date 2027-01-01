import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p52b312:Segment (check step 7 lev7 lev8) 39936 40064:=segChecked (a:=39936) (c:=128) (by decide +kernel)
private theorem ch8p52b313:Segment (check step 7 lev7 lev8) 40064 40192:=segChecked (a:=40064) (c:=128) (by decide +kernel)
private theorem ch8p52b314:Segment (check step 7 lev7 lev8) 40192 40320:=segChecked (a:=40192) (c:=128) (by decide +kernel)
private theorem ch8p52b315:Segment (check step 7 lev7 lev8) 40320 40448:=segChecked (a:=40320) (c:=128) (by decide +kernel)
private theorem ch8p52b316:Segment (check step 7 lev7 lev8) 40448 40576:=segChecked (a:=40448) (c:=128) (by decide +kernel)
private theorem ch8p52b317:Segment (check step 7 lev7 lev8) 40576 40704:=segChecked (a:=40576) (c:=128) (by decide +kernel)
theorem ch8p52:Segment (check step 7 lev7 lev8) 39936 40704:=(segMerge (segMerge ch8p52b312 (segMerge ch8p52b313 ch8p52b314)) (segMerge ch8p52b315 (segMerge ch8p52b316 ch8p52b317)))
end A5.Interval.Seven

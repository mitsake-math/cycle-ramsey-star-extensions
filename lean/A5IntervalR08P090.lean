import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p90b540:Segment (check step 7 lev7 lev8) 69120 69248:=segChecked (a:=69120) (c:=128) (by decide +kernel)
private theorem ch8p90b541:Segment (check step 7 lev7 lev8) 69248 69376:=segChecked (a:=69248) (c:=128) (by decide +kernel)
private theorem ch8p90b542:Segment (check step 7 lev7 lev8) 69376 69504:=segChecked (a:=69376) (c:=128) (by decide +kernel)
private theorem ch8p90b543:Segment (check step 7 lev7 lev8) 69504 69632:=segChecked (a:=69504) (c:=128) (by decide +kernel)
private theorem ch8p90b544:Segment (check step 7 lev7 lev8) 69632 69739:=segChecked (a:=69632) (c:=107) (by decide +kernel)
theorem ch8p90:Segment (check step 7 lev7 lev8) 69120 69739:=(segMerge (segMerge ch8p90b540 ch8p90b541) (segMerge ch8p90b542 (segMerge ch8p90b543 ch8p90b544)))
end A5.Interval.Seven

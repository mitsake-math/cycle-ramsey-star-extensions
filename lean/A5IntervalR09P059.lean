import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p59b354:Segment (check step 8 lev8 lev9) 45312 45440:=segChecked (a:=45312) (c:=128) (by decide +kernel)
private theorem ch9p59b355:Segment (check step 8 lev8 lev9) 45440 45568:=segChecked (a:=45440) (c:=128) (by decide +kernel)
private theorem ch9p59b356:Segment (check step 8 lev8 lev9) 45568 45696:=segChecked (a:=45568) (c:=128) (by decide +kernel)
private theorem ch9p59b357:Segment (check step 8 lev8 lev9) 45696 45824:=segChecked (a:=45696) (c:=128) (by decide +kernel)
private theorem ch9p59b358:Segment (check step 8 lev8 lev9) 45824 45952:=segChecked (a:=45824) (c:=128) (by decide +kernel)
private theorem ch9p59b359:Segment (check step 8 lev8 lev9) 45952 46080:=segChecked (a:=45952) (c:=128) (by decide +kernel)
theorem ch9p59:Segment (check step 8 lev8 lev9) 45312 46080:=(segMerge (segMerge ch9p59b354 (segMerge ch9p59b355 ch9p59b356)) (segMerge ch9p59b357 (segMerge ch9p59b358 ch9p59b359)))
end A5.Interval.Seven

import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p59b354:Segment (check step 6 lev6 lev7) 45312 45440:=segChecked (a:=45312) (c:=128) (by decide +kernel)
private theorem ch7p59b355:Segment (check step 6 lev6 lev7) 45440 45568:=segChecked (a:=45440) (c:=128) (by decide +kernel)
private theorem ch7p59b356:Segment (check step 6 lev6 lev7) 45568 45696:=segChecked (a:=45568) (c:=128) (by decide +kernel)
private theorem ch7p59b357:Segment (check step 6 lev6 lev7) 45696 45824:=segChecked (a:=45696) (c:=128) (by decide +kernel)
private theorem ch7p59b358:Segment (check step 6 lev6 lev7) 45824 45952:=segChecked (a:=45824) (c:=128) (by decide +kernel)
private theorem ch7p59b359:Segment (check step 6 lev6 lev7) 45952 46080:=segChecked (a:=45952) (c:=128) (by decide +kernel)
theorem ch7p59:Segment (check step 6 lev6 lev7) 45312 46080:=(segMerge (segMerge ch7p59b354 (segMerge ch7p59b355 ch7p59b356)) (segMerge ch7p59b357 (segMerge ch7p59b358 ch7p59b359)))
end A5.Interval.Seven

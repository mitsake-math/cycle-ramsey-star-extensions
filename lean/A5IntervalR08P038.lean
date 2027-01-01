import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p38b228:Segment (check step 7 lev7 lev8) 29184 29312:=segChecked (a:=29184) (c:=128) (by decide +kernel)
private theorem ch8p38b229:Segment (check step 7 lev7 lev8) 29312 29440:=segChecked (a:=29312) (c:=128) (by decide +kernel)
private theorem ch8p38b230:Segment (check step 7 lev7 lev8) 29440 29568:=segChecked (a:=29440) (c:=128) (by decide +kernel)
private theorem ch8p38b231:Segment (check step 7 lev7 lev8) 29568 29696:=segChecked (a:=29568) (c:=128) (by decide +kernel)
private theorem ch8p38b232:Segment (check step 7 lev7 lev8) 29696 29824:=segChecked (a:=29696) (c:=128) (by decide +kernel)
private theorem ch8p38b233:Segment (check step 7 lev7 lev8) 29824 29952:=segChecked (a:=29824) (c:=128) (by decide +kernel)
theorem ch8p38:Segment (check step 7 lev7 lev8) 29184 29952:=(segMerge (segMerge ch8p38b228 (segMerge ch8p38b229 ch8p38b230)) (segMerge ch8p38b231 (segMerge ch8p38b232 ch8p38b233)))
end A5.Interval.Seven

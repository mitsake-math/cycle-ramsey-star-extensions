import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p38b228:Segment (check step 6 lev6 lev7) 29184 29312:=segChecked (a:=29184) (c:=128) (by decide +kernel)
private theorem ch7p38b229:Segment (check step 6 lev6 lev7) 29312 29440:=segChecked (a:=29312) (c:=128) (by decide +kernel)
private theorem ch7p38b230:Segment (check step 6 lev6 lev7) 29440 29568:=segChecked (a:=29440) (c:=128) (by decide +kernel)
private theorem ch7p38b231:Segment (check step 6 lev6 lev7) 29568 29696:=segChecked (a:=29568) (c:=128) (by decide +kernel)
private theorem ch7p38b232:Segment (check step 6 lev6 lev7) 29696 29824:=segChecked (a:=29696) (c:=128) (by decide +kernel)
private theorem ch7p38b233:Segment (check step 6 lev6 lev7) 29824 29952:=segChecked (a:=29824) (c:=128) (by decide +kernel)
theorem ch7p38:Segment (check step 6 lev6 lev7) 29184 29952:=(segMerge (segMerge ch7p38b228 (segMerge ch7p38b229 ch7p38b230)) (segMerge ch7p38b231 (segMerge ch7p38b232 ch7p38b233)))
end A5.Interval.Seven

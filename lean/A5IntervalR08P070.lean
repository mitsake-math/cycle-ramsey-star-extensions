import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p70b420:Segment (check step 7 lev7 lev8) 53760 53888:=segChecked (a:=53760) (c:=128) (by decide +kernel)
private theorem ch8p70b421:Segment (check step 7 lev7 lev8) 53888 54016:=segChecked (a:=53888) (c:=128) (by decide +kernel)
private theorem ch8p70b422:Segment (check step 7 lev7 lev8) 54016 54144:=segChecked (a:=54016) (c:=128) (by decide +kernel)
private theorem ch8p70b423:Segment (check step 7 lev7 lev8) 54144 54272:=segChecked (a:=54144) (c:=128) (by decide +kernel)
private theorem ch8p70b424:Segment (check step 7 lev7 lev8) 54272 54400:=segChecked (a:=54272) (c:=128) (by decide +kernel)
private theorem ch8p70b425:Segment (check step 7 lev7 lev8) 54400 54528:=segChecked (a:=54400) (c:=128) (by decide +kernel)
theorem ch8p70:Segment (check step 7 lev7 lev8) 53760 54528:=(segMerge (segMerge ch8p70b420 (segMerge ch8p70b421 ch8p70b422)) (segMerge ch8p70b423 (segMerge ch8p70b424 ch8p70b425)))
end A5.Interval.Seven

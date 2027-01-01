import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p84b504:Segment (check step 7 lev7 lev8) 64512 64640:=segChecked (a:=64512) (c:=128) (by decide +kernel)
private theorem ch8p84b505:Segment (check step 7 lev7 lev8) 64640 64768:=segChecked (a:=64640) (c:=128) (by decide +kernel)
private theorem ch8p84b506:Segment (check step 7 lev7 lev8) 64768 64896:=segChecked (a:=64768) (c:=128) (by decide +kernel)
private theorem ch8p84b507:Segment (check step 7 lev7 lev8) 64896 65024:=segChecked (a:=64896) (c:=128) (by decide +kernel)
private theorem ch8p84b508:Segment (check step 7 lev7 lev8) 65024 65152:=segChecked (a:=65024) (c:=128) (by decide +kernel)
private theorem ch8p84b509:Segment (check step 7 lev7 lev8) 65152 65280:=segChecked (a:=65152) (c:=128) (by decide +kernel)
theorem ch8p84:Segment (check step 7 lev7 lev8) 64512 65280:=(segMerge (segMerge ch8p84b504 (segMerge ch8p84b505 ch8p84b506)) (segMerge ch8p84b507 (segMerge ch8p84b508 ch8p84b509)))
end A5.Interval.Seven

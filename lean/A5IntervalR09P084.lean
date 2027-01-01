import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p84b504:Segment (check step 8 lev8 lev9) 64512 64640:=segChecked (a:=64512) (c:=128) (by decide +kernel)
private theorem ch9p84b505:Segment (check step 8 lev8 lev9) 64640 64768:=segChecked (a:=64640) (c:=128) (by decide +kernel)
private theorem ch9p84b506:Segment (check step 8 lev8 lev9) 64768 64896:=segChecked (a:=64768) (c:=128) (by decide +kernel)
private theorem ch9p84b507:Segment (check step 8 lev8 lev9) 64896 65024:=segChecked (a:=64896) (c:=128) (by decide +kernel)
private theorem ch9p84b508:Segment (check step 8 lev8 lev9) 65024 65152:=segChecked (a:=65024) (c:=128) (by decide +kernel)
private theorem ch9p84b509:Segment (check step 8 lev8 lev9) 65152 65280:=segChecked (a:=65152) (c:=128) (by decide +kernel)
theorem ch9p84:Segment (check step 8 lev8 lev9) 64512 65280:=(segMerge (segMerge ch9p84b504 (segMerge ch9p84b505 ch9p84b506)) (segMerge ch9p84b507 (segMerge ch9p84b508 ch9p84b509)))
end A5.Interval.Seven

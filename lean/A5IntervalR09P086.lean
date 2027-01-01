import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p86b516:Segment (check step 8 lev8 lev9) 66048 66176:=segChecked (a:=66048) (c:=128) (by decide +kernel)
private theorem ch9p86b517:Segment (check step 8 lev8 lev9) 66176 66304:=segChecked (a:=66176) (c:=128) (by decide +kernel)
private theorem ch9p86b518:Segment (check step 8 lev8 lev9) 66304 66432:=segChecked (a:=66304) (c:=128) (by decide +kernel)
private theorem ch9p86b519:Segment (check step 8 lev8 lev9) 66432 66560:=segChecked (a:=66432) (c:=128) (by decide +kernel)
private theorem ch9p86b520:Segment (check step 8 lev8 lev9) 66560 66688:=segChecked (a:=66560) (c:=128) (by decide +kernel)
private theorem ch9p86b521:Segment (check step 8 lev8 lev9) 66688 66816:=segChecked (a:=66688) (c:=128) (by decide +kernel)
theorem ch9p86:Segment (check step 8 lev8 lev9) 66048 66816:=(segMerge (segMerge ch9p86b516 (segMerge ch9p86b517 ch9p86b518)) (segMerge ch9p86b519 (segMerge ch9p86b520 ch9p86b521)))
end A5.Interval.Seven

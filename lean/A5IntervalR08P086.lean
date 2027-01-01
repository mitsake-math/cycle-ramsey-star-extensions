import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p86b516:Segment (check step 7 lev7 lev8) 66048 66176:=segChecked (a:=66048) (c:=128) (by decide +kernel)
private theorem ch8p86b517:Segment (check step 7 lev7 lev8) 66176 66304:=segChecked (a:=66176) (c:=128) (by decide +kernel)
private theorem ch8p86b518:Segment (check step 7 lev7 lev8) 66304 66432:=segChecked (a:=66304) (c:=128) (by decide +kernel)
private theorem ch8p86b519:Segment (check step 7 lev7 lev8) 66432 66560:=segChecked (a:=66432) (c:=128) (by decide +kernel)
private theorem ch8p86b520:Segment (check step 7 lev7 lev8) 66560 66688:=segChecked (a:=66560) (c:=128) (by decide +kernel)
private theorem ch8p86b521:Segment (check step 7 lev7 lev8) 66688 66816:=segChecked (a:=66688) (c:=128) (by decide +kernel)
theorem ch8p86:Segment (check step 7 lev7 lev8) 66048 66816:=(segMerge (segMerge ch8p86b516 (segMerge ch8p86b517 ch8p86b518)) (segMerge ch8p86b519 (segMerge ch8p86b520 ch8p86b521)))
end A5.Interval.Seven

import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p88b528:Segment (check step 8 lev8 lev9) 67584 67712:=segChecked (a:=67584) (c:=128) (by decide +kernel)
private theorem ch9p88b529:Segment (check step 8 lev8 lev9) 67712 67749:=segChecked (a:=67712) (c:=37) (by decide +kernel)
theorem ch9p88:Segment (check step 8 lev8 lev9) 67584 67749:=(segMerge ch9p88b528 ch9p88b529)
end A5.Interval.Seven

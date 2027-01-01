import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p73b438:Segment (check step 8 lev8 lev9) 56064 56192:=segChecked (a:=56064) (c:=128) (by decide +kernel)
private theorem ch9p73b439:Segment (check step 8 lev8 lev9) 56192 56320:=segChecked (a:=56192) (c:=128) (by decide +kernel)
private theorem ch9p73b440:Segment (check step 8 lev8 lev9) 56320 56448:=segChecked (a:=56320) (c:=128) (by decide +kernel)
private theorem ch9p73b441:Segment (check step 8 lev8 lev9) 56448 56576:=segChecked (a:=56448) (c:=128) (by decide +kernel)
private theorem ch9p73b442:Segment (check step 8 lev8 lev9) 56576 56704:=segChecked (a:=56576) (c:=128) (by decide +kernel)
private theorem ch9p73b443:Segment (check step 8 lev8 lev9) 56704 56832:=segChecked (a:=56704) (c:=128) (by decide +kernel)
theorem ch9p73:Segment (check step 8 lev8 lev9) 56064 56832:=(segMerge (segMerge ch9p73b438 (segMerge ch9p73b439 ch9p73b440)) (segMerge ch9p73b441 (segMerge ch9p73b442 ch9p73b443)))
end A5.Interval.Seven

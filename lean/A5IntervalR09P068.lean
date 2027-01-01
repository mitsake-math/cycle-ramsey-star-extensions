import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p68b408:Segment (check step 8 lev8 lev9) 52224 52352:=segChecked (a:=52224) (c:=128) (by decide +kernel)
private theorem ch9p68b409:Segment (check step 8 lev8 lev9) 52352 52480:=segChecked (a:=52352) (c:=128) (by decide +kernel)
private theorem ch9p68b410:Segment (check step 8 lev8 lev9) 52480 52608:=segChecked (a:=52480) (c:=128) (by decide +kernel)
private theorem ch9p68b411:Segment (check step 8 lev8 lev9) 52608 52736:=segChecked (a:=52608) (c:=128) (by decide +kernel)
private theorem ch9p68b412:Segment (check step 8 lev8 lev9) 52736 52864:=segChecked (a:=52736) (c:=128) (by decide +kernel)
private theorem ch9p68b413:Segment (check step 8 lev8 lev9) 52864 52992:=segChecked (a:=52864) (c:=128) (by decide +kernel)
theorem ch9p68:Segment (check step 8 lev8 lev9) 52224 52992:=(segMerge (segMerge ch9p68b408 (segMerge ch9p68b409 ch9p68b410)) (segMerge ch9p68b411 (segMerge ch9p68b412 ch9p68b413)))
end A5.Interval.Seven

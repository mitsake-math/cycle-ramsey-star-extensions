import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p68b408:Segment (check step 6 lev6 lev7) 52224 52352:=segChecked (a:=52224) (c:=128) (by decide +kernel)
private theorem ch7p68b409:Segment (check step 6 lev6 lev7) 52352 52480:=segChecked (a:=52352) (c:=128) (by decide +kernel)
private theorem ch7p68b410:Segment (check step 6 lev6 lev7) 52480 52608:=segChecked (a:=52480) (c:=128) (by decide +kernel)
private theorem ch7p68b411:Segment (check step 6 lev6 lev7) 52608 52736:=segChecked (a:=52608) (c:=128) (by decide +kernel)
private theorem ch7p68b412:Segment (check step 6 lev6 lev7) 52736 52864:=segChecked (a:=52736) (c:=128) (by decide +kernel)
private theorem ch7p68b413:Segment (check step 6 lev6 lev7) 52864 52992:=segChecked (a:=52864) (c:=128) (by decide +kernel)
theorem ch7p68:Segment (check step 6 lev6 lev7) 52224 52992:=(segMerge (segMerge ch7p68b408 (segMerge ch7p68b409 ch7p68b410)) (segMerge ch7p68b411 (segMerge ch7p68b412 ch7p68b413)))
end A5.Interval.Seven

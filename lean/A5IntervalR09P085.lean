import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p85b510:Segment (check step 8 lev8 lev9) 65280 65408:=segChecked (a:=65280) (c:=128) (by decide +kernel)
private theorem ch9p85b511:Segment (check step 8 lev8 lev9) 65408 65536:=segChecked (a:=65408) (c:=128) (by decide +kernel)
private theorem ch9p85b512:Segment (check step 8 lev8 lev9) 65536 65664:=segChecked (a:=65536) (c:=128) (by decide +kernel)
private theorem ch9p85b513:Segment (check step 8 lev8 lev9) 65664 65792:=segChecked (a:=65664) (c:=128) (by decide +kernel)
private theorem ch9p85b514:Segment (check step 8 lev8 lev9) 65792 65920:=segChecked (a:=65792) (c:=128) (by decide +kernel)
private theorem ch9p85b515:Segment (check step 8 lev8 lev9) 65920 66048:=segChecked (a:=65920) (c:=128) (by decide +kernel)
theorem ch9p85:Segment (check step 8 lev8 lev9) 65280 66048:=(segMerge (segMerge ch9p85b510 (segMerge ch9p85b511 ch9p85b512)) (segMerge ch9p85b513 (segMerge ch9p85b514 ch9p85b515)))
end A5.Interval.Seven

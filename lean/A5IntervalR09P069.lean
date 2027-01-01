import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p69b414:Segment (check step 8 lev8 lev9) 52992 53120:=segChecked (a:=52992) (c:=128) (by decide +kernel)
private theorem ch9p69b415:Segment (check step 8 lev8 lev9) 53120 53248:=segChecked (a:=53120) (c:=128) (by decide +kernel)
private theorem ch9p69b416:Segment (check step 8 lev8 lev9) 53248 53376:=segChecked (a:=53248) (c:=128) (by decide +kernel)
private theorem ch9p69b417:Segment (check step 8 lev8 lev9) 53376 53504:=segChecked (a:=53376) (c:=128) (by decide +kernel)
private theorem ch9p69b418:Segment (check step 8 lev8 lev9) 53504 53632:=segChecked (a:=53504) (c:=128) (by decide +kernel)
private theorem ch9p69b419:Segment (check step 8 lev8 lev9) 53632 53760:=segChecked (a:=53632) (c:=128) (by decide +kernel)
theorem ch9p69:Segment (check step 8 lev8 lev9) 52992 53760:=(segMerge (segMerge ch9p69b414 (segMerge ch9p69b415 ch9p69b416)) (segMerge ch9p69b417 (segMerge ch9p69b418 ch9p69b419)))
end A5.Interval.Seven

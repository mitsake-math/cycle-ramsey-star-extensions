import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p71b426:Segment (check step 8 lev8 lev9) 54528 54656:=segChecked (a:=54528) (c:=128) (by decide +kernel)
private theorem ch9p71b427:Segment (check step 8 lev8 lev9) 54656 54784:=segChecked (a:=54656) (c:=128) (by decide +kernel)
private theorem ch9p71b428:Segment (check step 8 lev8 lev9) 54784 54912:=segChecked (a:=54784) (c:=128) (by decide +kernel)
private theorem ch9p71b429:Segment (check step 8 lev8 lev9) 54912 55040:=segChecked (a:=54912) (c:=128) (by decide +kernel)
private theorem ch9p71b430:Segment (check step 8 lev8 lev9) 55040 55168:=segChecked (a:=55040) (c:=128) (by decide +kernel)
private theorem ch9p71b431:Segment (check step 8 lev8 lev9) 55168 55296:=segChecked (a:=55168) (c:=128) (by decide +kernel)
theorem ch9p71:Segment (check step 8 lev8 lev9) 54528 55296:=(segMerge (segMerge ch9p71b426 (segMerge ch9p71b427 ch9p71b428)) (segMerge ch9p71b429 (segMerge ch9p71b430 ch9p71b431)))
end A5.Interval.Seven

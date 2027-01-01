import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p80b480:Segment (check step 8 lev8 lev9) 61440 61568:=segChecked (a:=61440) (c:=128) (by decide +kernel)
private theorem ch9p80b481:Segment (check step 8 lev8 lev9) 61568 61696:=segChecked (a:=61568) (c:=128) (by decide +kernel)
private theorem ch9p80b482:Segment (check step 8 lev8 lev9) 61696 61824:=segChecked (a:=61696) (c:=128) (by decide +kernel)
private theorem ch9p80b483:Segment (check step 8 lev8 lev9) 61824 61952:=segChecked (a:=61824) (c:=128) (by decide +kernel)
private theorem ch9p80b484:Segment (check step 8 lev8 lev9) 61952 62080:=segChecked (a:=61952) (c:=128) (by decide +kernel)
private theorem ch9p80b485:Segment (check step 8 lev8 lev9) 62080 62208:=segChecked (a:=62080) (c:=128) (by decide +kernel)
theorem ch9p80:Segment (check step 8 lev8 lev9) 61440 62208:=(segMerge (segMerge ch9p80b480 (segMerge ch9p80b481 ch9p80b482)) (segMerge ch9p80b483 (segMerge ch9p80b484 ch9p80b485)))
end A5.Interval.Seven

import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p9b54:Segment (check step 8 lev8 lev9) 6912 7040:=segChecked (a:=6912) (c:=128) (by decide +kernel)
private theorem ch9p9b55:Segment (check step 8 lev8 lev9) 7040 7168:=segChecked (a:=7040) (c:=128) (by decide +kernel)
private theorem ch9p9b56:Segment (check step 8 lev8 lev9) 7168 7296:=segChecked (a:=7168) (c:=128) (by decide +kernel)
private theorem ch9p9b57:Segment (check step 8 lev8 lev9) 7296 7424:=segChecked (a:=7296) (c:=128) (by decide +kernel)
private theorem ch9p9b58:Segment (check step 8 lev8 lev9) 7424 7552:=segChecked (a:=7424) (c:=128) (by decide +kernel)
private theorem ch9p9b59:Segment (check step 8 lev8 lev9) 7552 7680:=segChecked (a:=7552) (c:=128) (by decide +kernel)
theorem ch9p9:Segment (check step 8 lev8 lev9) 6912 7680:=(segMerge (segMerge ch9p9b54 (segMerge ch9p9b55 ch9p9b56)) (segMerge ch9p9b57 (segMerge ch9p9b58 ch9p9b59)))
end A5.Interval.Seven

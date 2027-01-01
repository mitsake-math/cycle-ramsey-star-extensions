import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p9b54:Segment (check step 9 lev9 lev10) 6912 7040:=segChecked (a:=6912) (c:=128) (by decide +kernel)
private theorem ch10p9b55:Segment (check step 9 lev9 lev10) 7040 7168:=segChecked (a:=7040) (c:=128) (by decide +kernel)
private theorem ch10p9b56:Segment (check step 9 lev9 lev10) 7168 7296:=segChecked (a:=7168) (c:=128) (by decide +kernel)
private theorem ch10p9b57:Segment (check step 9 lev9 lev10) 7296 7424:=segChecked (a:=7296) (c:=128) (by decide +kernel)
private theorem ch10p9b58:Segment (check step 9 lev9 lev10) 7424 7552:=segChecked (a:=7424) (c:=128) (by decide +kernel)
private theorem ch10p9b59:Segment (check step 9 lev9 lev10) 7552 7680:=segChecked (a:=7552) (c:=128) (by decide +kernel)
theorem ch10p9:Segment (check step 9 lev9 lev10) 6912 7680:=(segMerge (segMerge ch10p9b54 (segMerge ch10p9b55 ch10p9b56)) (segMerge ch10p9b57 (segMerge ch10p9b58 ch10p9b59)))
end A5.Interval.Seven

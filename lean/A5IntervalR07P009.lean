import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p9b54:Segment (check step 6 lev6 lev7) 6912 7040:=segChecked (a:=6912) (c:=128) (by decide +kernel)
private theorem ch7p9b55:Segment (check step 6 lev6 lev7) 7040 7168:=segChecked (a:=7040) (c:=128) (by decide +kernel)
private theorem ch7p9b56:Segment (check step 6 lev6 lev7) 7168 7296:=segChecked (a:=7168) (c:=128) (by decide +kernel)
private theorem ch7p9b57:Segment (check step 6 lev6 lev7) 7296 7424:=segChecked (a:=7296) (c:=128) (by decide +kernel)
private theorem ch7p9b58:Segment (check step 6 lev6 lev7) 7424 7552:=segChecked (a:=7424) (c:=128) (by decide +kernel)
private theorem ch7p9b59:Segment (check step 6 lev6 lev7) 7552 7680:=segChecked (a:=7552) (c:=128) (by decide +kernel)
theorem ch7p9:Segment (check step 6 lev6 lev7) 6912 7680:=(segMerge (segMerge ch7p9b54 (segMerge ch7p9b55 ch7p9b56)) (segMerge ch7p9b57 (segMerge ch7p9b58 ch7p9b59)))
end A5.Interval.Seven

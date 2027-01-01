import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p9b54:Segment (check step 7 lev7 lev8) 6912 7040:=segChecked (a:=6912) (c:=128) (by decide +kernel)
private theorem ch8p9b55:Segment (check step 7 lev7 lev8) 7040 7168:=segChecked (a:=7040) (c:=128) (by decide +kernel)
private theorem ch8p9b56:Segment (check step 7 lev7 lev8) 7168 7296:=segChecked (a:=7168) (c:=128) (by decide +kernel)
private theorem ch8p9b57:Segment (check step 7 lev7 lev8) 7296 7424:=segChecked (a:=7296) (c:=128) (by decide +kernel)
private theorem ch8p9b58:Segment (check step 7 lev7 lev8) 7424 7552:=segChecked (a:=7424) (c:=128) (by decide +kernel)
private theorem ch8p9b59:Segment (check step 7 lev7 lev8) 7552 7680:=segChecked (a:=7552) (c:=128) (by decide +kernel)
theorem ch8p9:Segment (check step 7 lev7 lev8) 6912 7680:=(segMerge (segMerge ch8p9b54 (segMerge ch8p9b55 ch8p9b56)) (segMerge ch8p9b57 (segMerge ch8p9b58 ch8p9b59)))
end A5.Interval.Seven

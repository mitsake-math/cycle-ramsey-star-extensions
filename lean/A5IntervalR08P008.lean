import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p8b48:Segment (check step 7 lev7 lev8) 6144 6272:=segChecked (a:=6144) (c:=128) (by decide +kernel)
private theorem ch8p8b49:Segment (check step 7 lev7 lev8) 6272 6400:=segChecked (a:=6272) (c:=128) (by decide +kernel)
private theorem ch8p8b50:Segment (check step 7 lev7 lev8) 6400 6528:=segChecked (a:=6400) (c:=128) (by decide +kernel)
private theorem ch8p8b51:Segment (check step 7 lev7 lev8) 6528 6656:=segChecked (a:=6528) (c:=128) (by decide +kernel)
private theorem ch8p8b52:Segment (check step 7 lev7 lev8) 6656 6784:=segChecked (a:=6656) (c:=128) (by decide +kernel)
private theorem ch8p8b53:Segment (check step 7 lev7 lev8) 6784 6912:=segChecked (a:=6784) (c:=128) (by decide +kernel)
theorem ch8p8:Segment (check step 7 lev7 lev8) 6144 6912:=(segMerge (segMerge ch8p8b48 (segMerge ch8p8b49 ch8p8b50)) (segMerge ch8p8b51 (segMerge ch8p8b52 ch8p8b53)))
end A5.Interval.Seven

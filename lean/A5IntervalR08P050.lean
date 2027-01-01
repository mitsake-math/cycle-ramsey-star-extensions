import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p50b300:Segment (check step 7 lev7 lev8) 38400 38528:=segChecked (a:=38400) (c:=128) (by decide +kernel)
private theorem ch8p50b301:Segment (check step 7 lev7 lev8) 38528 38656:=segChecked (a:=38528) (c:=128) (by decide +kernel)
private theorem ch8p50b302:Segment (check step 7 lev7 lev8) 38656 38784:=segChecked (a:=38656) (c:=128) (by decide +kernel)
private theorem ch8p50b303:Segment (check step 7 lev7 lev8) 38784 38912:=segChecked (a:=38784) (c:=128) (by decide +kernel)
private theorem ch8p50b304:Segment (check step 7 lev7 lev8) 38912 39040:=segChecked (a:=38912) (c:=128) (by decide +kernel)
private theorem ch8p50b305:Segment (check step 7 lev7 lev8) 39040 39168:=segChecked (a:=39040) (c:=128) (by decide +kernel)
theorem ch8p50:Segment (check step 7 lev7 lev8) 38400 39168:=(segMerge (segMerge ch8p50b300 (segMerge ch8p50b301 ch8p50b302)) (segMerge ch8p50b303 (segMerge ch8p50b304 ch8p50b305)))
end A5.Interval.Seven

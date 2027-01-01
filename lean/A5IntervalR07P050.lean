import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p50b300:Segment (check step 6 lev6 lev7) 38400 38528:=segChecked (a:=38400) (c:=128) (by decide +kernel)
private theorem ch7p50b301:Segment (check step 6 lev6 lev7) 38528 38656:=segChecked (a:=38528) (c:=128) (by decide +kernel)
private theorem ch7p50b302:Segment (check step 6 lev6 lev7) 38656 38784:=segChecked (a:=38656) (c:=128) (by decide +kernel)
private theorem ch7p50b303:Segment (check step 6 lev6 lev7) 38784 38912:=segChecked (a:=38784) (c:=128) (by decide +kernel)
private theorem ch7p50b304:Segment (check step 6 lev6 lev7) 38912 39040:=segChecked (a:=38912) (c:=128) (by decide +kernel)
private theorem ch7p50b305:Segment (check step 6 lev6 lev7) 39040 39168:=segChecked (a:=39040) (c:=128) (by decide +kernel)
theorem ch7p50:Segment (check step 6 lev6 lev7) 38400 39168:=(segMerge (segMerge ch7p50b300 (segMerge ch7p50b301 ch7p50b302)) (segMerge ch7p50b303 (segMerge ch7p50b304 ch7p50b305)))
end A5.Interval.Seven

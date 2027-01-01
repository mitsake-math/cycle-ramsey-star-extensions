import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p50b300:Segment (check step 9 lev9 lev10) 38400 38528:=segChecked (a:=38400) (c:=128) (by decide +kernel)
private theorem ch10p50b301:Segment (check step 9 lev9 lev10) 38528 38656:=segChecked (a:=38528) (c:=128) (by decide +kernel)
private theorem ch10p50b302:Segment (check step 9 lev9 lev10) 38656 38784:=segChecked (a:=38656) (c:=128) (by decide +kernel)
private theorem ch10p50b303:Segment (check step 9 lev9 lev10) 38784 38912:=segChecked (a:=38784) (c:=128) (by decide +kernel)
private theorem ch10p50b304:Segment (check step 9 lev9 lev10) 38912 39040:=segChecked (a:=38912) (c:=128) (by decide +kernel)
private theorem ch10p50b305:Segment (check step 9 lev9 lev10) 39040 39168:=segChecked (a:=39040) (c:=128) (by decide +kernel)
theorem ch10p50:Segment (check step 9 lev9 lev10) 38400 39168:=(segMerge (segMerge ch10p50b300 (segMerge ch10p50b301 ch10p50b302)) (segMerge ch10p50b303 (segMerge ch10p50b304 ch10p50b305)))
end A5.Interval.Seven

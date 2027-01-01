import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p3b18:Segment (check step 8 lev8 lev9) 2304 2432:=segChecked (a:=2304) (c:=128) (by decide +kernel)
private theorem ch9p3b19:Segment (check step 8 lev8 lev9) 2432 2560:=segChecked (a:=2432) (c:=128) (by decide +kernel)
private theorem ch9p3b20:Segment (check step 8 lev8 lev9) 2560 2688:=segChecked (a:=2560) (c:=128) (by decide +kernel)
private theorem ch9p3b21:Segment (check step 8 lev8 lev9) 2688 2816:=segChecked (a:=2688) (c:=128) (by decide +kernel)
private theorem ch9p3b22:Segment (check step 8 lev8 lev9) 2816 2944:=segChecked (a:=2816) (c:=128) (by decide +kernel)
private theorem ch9p3b23:Segment (check step 8 lev8 lev9) 2944 3072:=segChecked (a:=2944) (c:=128) (by decide +kernel)
theorem ch9p3:Segment (check step 8 lev8 lev9) 2304 3072:=(segMerge (segMerge ch9p3b18 (segMerge ch9p3b19 ch9p3b20)) (segMerge ch9p3b21 (segMerge ch9p3b22 ch9p3b23)))
end A5.Interval.Seven

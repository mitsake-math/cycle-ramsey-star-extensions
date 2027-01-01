import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p22b132:Segment (check step 8 lev8 lev9) 16896 17024:=segChecked (a:=16896) (c:=128) (by decide +kernel)
private theorem ch9p22b133:Segment (check step 8 lev8 lev9) 17024 17152:=segChecked (a:=17024) (c:=128) (by decide +kernel)
private theorem ch9p22b134:Segment (check step 8 lev8 lev9) 17152 17280:=segChecked (a:=17152) (c:=128) (by decide +kernel)
private theorem ch9p22b135:Segment (check step 8 lev8 lev9) 17280 17408:=segChecked (a:=17280) (c:=128) (by decide +kernel)
private theorem ch9p22b136:Segment (check step 8 lev8 lev9) 17408 17536:=segChecked (a:=17408) (c:=128) (by decide +kernel)
private theorem ch9p22b137:Segment (check step 8 lev8 lev9) 17536 17664:=segChecked (a:=17536) (c:=128) (by decide +kernel)
theorem ch9p22:Segment (check step 8 lev8 lev9) 16896 17664:=(segMerge (segMerge ch9p22b132 (segMerge ch9p22b133 ch9p22b134)) (segMerge ch9p22b135 (segMerge ch9p22b136 ch9p22b137)))
end A5.Interval.Seven

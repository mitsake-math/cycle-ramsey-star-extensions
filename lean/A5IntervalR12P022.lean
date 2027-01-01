import A5IntervalData11
import A5IntervalData12
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch12p22b132:Segment (check step 11 lev11 lev12) 16896 17024:=segChecked (a:=16896) (c:=128) (by decide +kernel)
private theorem ch12p22b133:Segment (check step 11 lev11 lev12) 17024 17152:=segChecked (a:=17024) (c:=128) (by decide +kernel)
private theorem ch12p22b134:Segment (check step 11 lev11 lev12) 17152 17280:=segChecked (a:=17152) (c:=128) (by decide +kernel)
private theorem ch12p22b135:Segment (check step 11 lev11 lev12) 17280 17408:=segChecked (a:=17280) (c:=128) (by decide +kernel)
private theorem ch12p22b136:Segment (check step 11 lev11 lev12) 17408 17536:=segChecked (a:=17408) (c:=128) (by decide +kernel)
private theorem ch12p22b137:Segment (check step 11 lev11 lev12) 17536 17664:=segChecked (a:=17536) (c:=128) (by decide +kernel)
theorem ch12p22:Segment (check step 11 lev11 lev12) 16896 17664:=(segMerge (segMerge ch12p22b132 (segMerge ch12p22b133 ch12p22b134)) (segMerge ch12p22b135 (segMerge ch12p22b136 ch12p22b137)))
end A5.Interval.Seven

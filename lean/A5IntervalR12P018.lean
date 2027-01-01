import A5IntervalData11
import A5IntervalData12
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch12p18b108:Segment (check step 11 lev11 lev12) 13824 13952:=segChecked (a:=13824) (c:=128) (by decide +kernel)
private theorem ch12p18b109:Segment (check step 11 lev11 lev12) 13952 14080:=segChecked (a:=13952) (c:=128) (by decide +kernel)
private theorem ch12p18b110:Segment (check step 11 lev11 lev12) 14080 14208:=segChecked (a:=14080) (c:=128) (by decide +kernel)
private theorem ch12p18b111:Segment (check step 11 lev11 lev12) 14208 14336:=segChecked (a:=14208) (c:=128) (by decide +kernel)
private theorem ch12p18b112:Segment (check step 11 lev11 lev12) 14336 14464:=segChecked (a:=14336) (c:=128) (by decide +kernel)
private theorem ch12p18b113:Segment (check step 11 lev11 lev12) 14464 14592:=segChecked (a:=14464) (c:=128) (by decide +kernel)
theorem ch12p18:Segment (check step 11 lev11 lev12) 13824 14592:=(segMerge (segMerge ch12p18b108 (segMerge ch12p18b109 ch12p18b110)) (segMerge ch12p18b111 (segMerge ch12p18b112 ch12p18b113)))
end A5.Interval.Seven

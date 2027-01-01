import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p18b108:Segment (check step 10 lev10 lev11) 13824 13952:=segChecked (a:=13824) (c:=128) (by decide +kernel)
private theorem ch11p18b109:Segment (check step 10 lev10 lev11) 13952 14080:=segChecked (a:=13952) (c:=128) (by decide +kernel)
private theorem ch11p18b110:Segment (check step 10 lev10 lev11) 14080 14208:=segChecked (a:=14080) (c:=128) (by decide +kernel)
private theorem ch11p18b111:Segment (check step 10 lev10 lev11) 14208 14336:=segChecked (a:=14208) (c:=128) (by decide +kernel)
private theorem ch11p18b112:Segment (check step 10 lev10 lev11) 14336 14464:=segChecked (a:=14336) (c:=128) (by decide +kernel)
private theorem ch11p18b113:Segment (check step 10 lev10 lev11) 14464 14592:=segChecked (a:=14464) (c:=128) (by decide +kernel)
theorem ch11p18:Segment (check step 10 lev10 lev11) 13824 14592:=(segMerge (segMerge ch11p18b108 (segMerge ch11p18b109 ch11p18b110)) (segMerge ch11p18b111 (segMerge ch11p18b112 ch11p18b113)))
end A5.Interval.Seven

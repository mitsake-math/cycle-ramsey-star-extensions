import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p16b96:Segment (check step 10 lev10 lev11) 12288 12416:=segChecked (a:=12288) (c:=128) (by decide +kernel)
private theorem ch11p16b97:Segment (check step 10 lev10 lev11) 12416 12544:=segChecked (a:=12416) (c:=128) (by decide +kernel)
private theorem ch11p16b98:Segment (check step 10 lev10 lev11) 12544 12672:=segChecked (a:=12544) (c:=128) (by decide +kernel)
private theorem ch11p16b99:Segment (check step 10 lev10 lev11) 12672 12800:=segChecked (a:=12672) (c:=128) (by decide +kernel)
private theorem ch11p16b100:Segment (check step 10 lev10 lev11) 12800 12928:=segChecked (a:=12800) (c:=128) (by decide +kernel)
private theorem ch11p16b101:Segment (check step 10 lev10 lev11) 12928 13056:=segChecked (a:=12928) (c:=128) (by decide +kernel)
theorem ch11p16:Segment (check step 10 lev10 lev11) 12288 13056:=(segMerge (segMerge ch11p16b96 (segMerge ch11p16b97 ch11p16b98)) (segMerge ch11p16b99 (segMerge ch11p16b100 ch11p16b101)))
end A5.Interval.Seven

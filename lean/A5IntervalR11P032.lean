import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p32b192:Segment (check step 10 lev10 lev11) 24576 24704:=segChecked (a:=24576) (c:=128) (by decide +kernel)
private theorem ch11p32b193:Segment (check step 10 lev10 lev11) 24704 24832:=segChecked (a:=24704) (c:=128) (by decide +kernel)
private theorem ch11p32b194:Segment (check step 10 lev10 lev11) 24832 24960:=segChecked (a:=24832) (c:=128) (by decide +kernel)
private theorem ch11p32b195:Segment (check step 10 lev10 lev11) 24960 25088:=segChecked (a:=24960) (c:=128) (by decide +kernel)
private theorem ch11p32b196:Segment (check step 10 lev10 lev11) 25088 25216:=segChecked (a:=25088) (c:=128) (by decide +kernel)
private theorem ch11p32b197:Segment (check step 10 lev10 lev11) 25216 25344:=segChecked (a:=25216) (c:=128) (by decide +kernel)
theorem ch11p32:Segment (check step 10 lev10 lev11) 24576 25344:=(segMerge (segMerge ch11p32b192 (segMerge ch11p32b193 ch11p32b194)) (segMerge ch11p32b195 (segMerge ch11p32b196 ch11p32b197)))
end A5.Interval.Seven

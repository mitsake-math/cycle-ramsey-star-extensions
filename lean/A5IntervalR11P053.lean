import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p53b318:Segment (check step 10 lev10 lev11) 40704 40832:=segChecked (a:=40704) (c:=128) (by decide +kernel)
private theorem ch11p53b319:Segment (check step 10 lev10 lev11) 40832 40960:=segChecked (a:=40832) (c:=128) (by decide +kernel)
private theorem ch11p53b320:Segment (check step 10 lev10 lev11) 40960 41088:=segChecked (a:=40960) (c:=128) (by decide +kernel)
private theorem ch11p53b321:Segment (check step 10 lev10 lev11) 41088 41216:=segChecked (a:=41088) (c:=128) (by decide +kernel)
private theorem ch11p53b322:Segment (check step 10 lev10 lev11) 41216 41344:=segChecked (a:=41216) (c:=128) (by decide +kernel)
private theorem ch11p53b323:Segment (check step 10 lev10 lev11) 41344 41472:=segChecked (a:=41344) (c:=128) (by decide +kernel)
theorem ch11p53:Segment (check step 10 lev10 lev11) 40704 41472:=(segMerge (segMerge ch11p53b318 (segMerge ch11p53b319 ch11p53b320)) (segMerge ch11p53b321 (segMerge ch11p53b322 ch11p53b323)))
end A5.Interval.Seven

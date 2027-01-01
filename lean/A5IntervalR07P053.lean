import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p53b318:Segment (check step 6 lev6 lev7) 40704 40832:=segChecked (a:=40704) (c:=128) (by decide +kernel)
private theorem ch7p53b319:Segment (check step 6 lev6 lev7) 40832 40960:=segChecked (a:=40832) (c:=128) (by decide +kernel)
private theorem ch7p53b320:Segment (check step 6 lev6 lev7) 40960 41088:=segChecked (a:=40960) (c:=128) (by decide +kernel)
private theorem ch7p53b321:Segment (check step 6 lev6 lev7) 41088 41216:=segChecked (a:=41088) (c:=128) (by decide +kernel)
private theorem ch7p53b322:Segment (check step 6 lev6 lev7) 41216 41344:=segChecked (a:=41216) (c:=128) (by decide +kernel)
private theorem ch7p53b323:Segment (check step 6 lev6 lev7) 41344 41472:=segChecked (a:=41344) (c:=128) (by decide +kernel)
theorem ch7p53:Segment (check step 6 lev6 lev7) 40704 41472:=(segMerge (segMerge ch7p53b318 (segMerge ch7p53b319 ch7p53b320)) (segMerge ch7p53b321 (segMerge ch7p53b322 ch7p53b323)))
end A5.Interval.Seven

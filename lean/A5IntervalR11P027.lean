import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p27b162:Segment (check step 10 lev10 lev11) 20736 20864:=segChecked (a:=20736) (c:=128) (by decide +kernel)
private theorem ch11p27b163:Segment (check step 10 lev10 lev11) 20864 20992:=segChecked (a:=20864) (c:=128) (by decide +kernel)
private theorem ch11p27b164:Segment (check step 10 lev10 lev11) 20992 21120:=segChecked (a:=20992) (c:=128) (by decide +kernel)
private theorem ch11p27b165:Segment (check step 10 lev10 lev11) 21120 21248:=segChecked (a:=21120) (c:=128) (by decide +kernel)
private theorem ch11p27b166:Segment (check step 10 lev10 lev11) 21248 21376:=segChecked (a:=21248) (c:=128) (by decide +kernel)
private theorem ch11p27b167:Segment (check step 10 lev10 lev11) 21376 21504:=segChecked (a:=21376) (c:=128) (by decide +kernel)
theorem ch11p27:Segment (check step 10 lev10 lev11) 20736 21504:=(segMerge (segMerge ch11p27b162 (segMerge ch11p27b163 ch11p27b164)) (segMerge ch11p27b165 (segMerge ch11p27b166 ch11p27b167)))
end A5.Interval.Seven

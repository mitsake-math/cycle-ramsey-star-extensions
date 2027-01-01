import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p1b6:Segment (check step 10 lev10 lev11) 768 896:=segChecked (a:=768) (c:=128) (by decide +kernel)
private theorem ch11p1b7:Segment (check step 10 lev10 lev11) 896 1024:=segChecked (a:=896) (c:=128) (by decide +kernel)
private theorem ch11p1b8:Segment (check step 10 lev10 lev11) 1024 1152:=segChecked (a:=1024) (c:=128) (by decide +kernel)
private theorem ch11p1b9:Segment (check step 10 lev10 lev11) 1152 1280:=segChecked (a:=1152) (c:=128) (by decide +kernel)
private theorem ch11p1b10:Segment (check step 10 lev10 lev11) 1280 1408:=segChecked (a:=1280) (c:=128) (by decide +kernel)
private theorem ch11p1b11:Segment (check step 10 lev10 lev11) 1408 1536:=segChecked (a:=1408) (c:=128) (by decide +kernel)
theorem ch11p1:Segment (check step 10 lev10 lev11) 768 1536:=(segMerge (segMerge ch11p1b6 (segMerge ch11p1b7 ch11p1b8)) (segMerge ch11p1b9 (segMerge ch11p1b10 ch11p1b11)))
end A5.Interval.Seven

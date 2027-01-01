import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p8b48:Segment (check step 10 lev10 lev11) 6144 6272:=segChecked (a:=6144) (c:=128) (by decide +kernel)
private theorem ch11p8b49:Segment (check step 10 lev10 lev11) 6272 6400:=segChecked (a:=6272) (c:=128) (by decide +kernel)
private theorem ch11p8b50:Segment (check step 10 lev10 lev11) 6400 6528:=segChecked (a:=6400) (c:=128) (by decide +kernel)
private theorem ch11p8b51:Segment (check step 10 lev10 lev11) 6528 6656:=segChecked (a:=6528) (c:=128) (by decide +kernel)
private theorem ch11p8b52:Segment (check step 10 lev10 lev11) 6656 6784:=segChecked (a:=6656) (c:=128) (by decide +kernel)
private theorem ch11p8b53:Segment (check step 10 lev10 lev11) 6784 6912:=segChecked (a:=6784) (c:=128) (by decide +kernel)
theorem ch11p8:Segment (check step 10 lev10 lev11) 6144 6912:=(segMerge (segMerge ch11p8b48 (segMerge ch11p8b49 ch11p8b50)) (segMerge ch11p8b51 (segMerge ch11p8b52 ch11p8b53)))
end A5.Interval.Seven

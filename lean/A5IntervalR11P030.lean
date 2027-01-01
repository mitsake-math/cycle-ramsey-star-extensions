import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p30b180:Segment (check step 10 lev10 lev11) 23040 23168:=segChecked (a:=23040) (c:=128) (by decide +kernel)
private theorem ch11p30b181:Segment (check step 10 lev10 lev11) 23168 23296:=segChecked (a:=23168) (c:=128) (by decide +kernel)
private theorem ch11p30b182:Segment (check step 10 lev10 lev11) 23296 23424:=segChecked (a:=23296) (c:=128) (by decide +kernel)
private theorem ch11p30b183:Segment (check step 10 lev10 lev11) 23424 23552:=segChecked (a:=23424) (c:=128) (by decide +kernel)
private theorem ch11p30b184:Segment (check step 10 lev10 lev11) 23552 23680:=segChecked (a:=23552) (c:=128) (by decide +kernel)
private theorem ch11p30b185:Segment (check step 10 lev10 lev11) 23680 23808:=segChecked (a:=23680) (c:=128) (by decide +kernel)
theorem ch11p30:Segment (check step 10 lev10 lev11) 23040 23808:=(segMerge (segMerge ch11p30b180 (segMerge ch11p30b181 ch11p30b182)) (segMerge ch11p30b183 (segMerge ch11p30b184 ch11p30b185)))
end A5.Interval.Seven

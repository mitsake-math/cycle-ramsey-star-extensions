import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p13b78:Segment (check step 10 lev10 lev11) 9984 10112:=segChecked (a:=9984) (c:=128) (by decide +kernel)
private theorem ch11p13b79:Segment (check step 10 lev10 lev11) 10112 10240:=segChecked (a:=10112) (c:=128) (by decide +kernel)
private theorem ch11p13b80:Segment (check step 10 lev10 lev11) 10240 10368:=segChecked (a:=10240) (c:=128) (by decide +kernel)
private theorem ch11p13b81:Segment (check step 10 lev10 lev11) 10368 10496:=segChecked (a:=10368) (c:=128) (by decide +kernel)
private theorem ch11p13b82:Segment (check step 10 lev10 lev11) 10496 10624:=segChecked (a:=10496) (c:=128) (by decide +kernel)
private theorem ch11p13b83:Segment (check step 10 lev10 lev11) 10624 10752:=segChecked (a:=10624) (c:=128) (by decide +kernel)
theorem ch11p13:Segment (check step 10 lev10 lev11) 9984 10752:=(segMerge (segMerge ch11p13b78 (segMerge ch11p13b79 ch11p13b80)) (segMerge ch11p13b81 (segMerge ch11p13b82 ch11p13b83)))
end A5.Interval.Seven

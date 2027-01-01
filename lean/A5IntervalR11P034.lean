import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p34b204:Segment (check step 10 lev10 lev11) 26112 26240:=segChecked (a:=26112) (c:=128) (by decide +kernel)
private theorem ch11p34b205:Segment (check step 10 lev10 lev11) 26240 26368:=segChecked (a:=26240) (c:=128) (by decide +kernel)
private theorem ch11p34b206:Segment (check step 10 lev10 lev11) 26368 26496:=segChecked (a:=26368) (c:=128) (by decide +kernel)
private theorem ch11p34b207:Segment (check step 10 lev10 lev11) 26496 26624:=segChecked (a:=26496) (c:=128) (by decide +kernel)
private theorem ch11p34b208:Segment (check step 10 lev10 lev11) 26624 26752:=segChecked (a:=26624) (c:=128) (by decide +kernel)
private theorem ch11p34b209:Segment (check step 10 lev10 lev11) 26752 26880:=segChecked (a:=26752) (c:=128) (by decide +kernel)
theorem ch11p34:Segment (check step 10 lev10 lev11) 26112 26880:=(segMerge (segMerge ch11p34b204 (segMerge ch11p34b205 ch11p34b206)) (segMerge ch11p34b207 (segMerge ch11p34b208 ch11p34b209)))
end A5.Interval.Seven

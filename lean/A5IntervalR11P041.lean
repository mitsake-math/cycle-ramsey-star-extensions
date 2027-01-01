import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p41b246:Segment (check step 10 lev10 lev11) 31488 31616:=segChecked (a:=31488) (c:=128) (by decide +kernel)
private theorem ch11p41b247:Segment (check step 10 lev10 lev11) 31616 31744:=segChecked (a:=31616) (c:=128) (by decide +kernel)
private theorem ch11p41b248:Segment (check step 10 lev10 lev11) 31744 31872:=segChecked (a:=31744) (c:=128) (by decide +kernel)
private theorem ch11p41b249:Segment (check step 10 lev10 lev11) 31872 32000:=segChecked (a:=31872) (c:=128) (by decide +kernel)
private theorem ch11p41b250:Segment (check step 10 lev10 lev11) 32000 32128:=segChecked (a:=32000) (c:=128) (by decide +kernel)
private theorem ch11p41b251:Segment (check step 10 lev10 lev11) 32128 32256:=segChecked (a:=32128) (c:=128) (by decide +kernel)
theorem ch11p41:Segment (check step 10 lev10 lev11) 31488 32256:=(segMerge (segMerge ch11p41b246 (segMerge ch11p41b247 ch11p41b248)) (segMerge ch11p41b249 (segMerge ch11p41b250 ch11p41b251)))
end A5.Interval.Seven

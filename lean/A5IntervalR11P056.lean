import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p56b336:Segment (check step 10 lev10 lev11) 43008 43136:=segChecked (a:=43008) (c:=128) (by decide +kernel)
private theorem ch11p56b337:Segment (check step 10 lev10 lev11) 43136 43264:=segChecked (a:=43136) (c:=128) (by decide +kernel)
private theorem ch11p56b338:Segment (check step 10 lev10 lev11) 43264 43392:=segChecked (a:=43264) (c:=128) (by decide +kernel)
private theorem ch11p56b339:Segment (check step 10 lev10 lev11) 43392 43520:=segChecked (a:=43392) (c:=128) (by decide +kernel)
private theorem ch11p56b340:Segment (check step 10 lev10 lev11) 43520 43648:=segChecked (a:=43520) (c:=128) (by decide +kernel)
private theorem ch11p56b341:Segment (check step 10 lev10 lev11) 43648 43776:=segChecked (a:=43648) (c:=128) (by decide +kernel)
theorem ch11p56:Segment (check step 10 lev10 lev11) 43008 43776:=(segMerge (segMerge ch11p56b336 (segMerge ch11p56b337 ch11p56b338)) (segMerge ch11p56b339 (segMerge ch11p56b340 ch11p56b341)))
end A5.Interval.Seven

import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p51b306:Segment (check step 10 lev10 lev11) 39168 39296:=segChecked (a:=39168) (c:=128) (by decide +kernel)
private theorem ch11p51b307:Segment (check step 10 lev10 lev11) 39296 39424:=segChecked (a:=39296) (c:=128) (by decide +kernel)
private theorem ch11p51b308:Segment (check step 10 lev10 lev11) 39424 39552:=segChecked (a:=39424) (c:=128) (by decide +kernel)
private theorem ch11p51b309:Segment (check step 10 lev10 lev11) 39552 39680:=segChecked (a:=39552) (c:=128) (by decide +kernel)
private theorem ch11p51b310:Segment (check step 10 lev10 lev11) 39680 39808:=segChecked (a:=39680) (c:=128) (by decide +kernel)
private theorem ch11p51b311:Segment (check step 10 lev10 lev11) 39808 39936:=segChecked (a:=39808) (c:=128) (by decide +kernel)
theorem ch11p51:Segment (check step 10 lev10 lev11) 39168 39936:=(segMerge (segMerge ch11p51b306 (segMerge ch11p51b307 ch11p51b308)) (segMerge ch11p51b309 (segMerge ch11p51b310 ch11p51b311)))
end A5.Interval.Seven

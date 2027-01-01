import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p51b306:Segment (check step 8 lev8 lev9) 39168 39296:=segChecked (a:=39168) (c:=128) (by decide +kernel)
private theorem ch9p51b307:Segment (check step 8 lev8 lev9) 39296 39424:=segChecked (a:=39296) (c:=128) (by decide +kernel)
private theorem ch9p51b308:Segment (check step 8 lev8 lev9) 39424 39552:=segChecked (a:=39424) (c:=128) (by decide +kernel)
private theorem ch9p51b309:Segment (check step 8 lev8 lev9) 39552 39680:=segChecked (a:=39552) (c:=128) (by decide +kernel)
private theorem ch9p51b310:Segment (check step 8 lev8 lev9) 39680 39808:=segChecked (a:=39680) (c:=128) (by decide +kernel)
private theorem ch9p51b311:Segment (check step 8 lev8 lev9) 39808 39936:=segChecked (a:=39808) (c:=128) (by decide +kernel)
theorem ch9p51:Segment (check step 8 lev8 lev9) 39168 39936:=(segMerge (segMerge ch9p51b306 (segMerge ch9p51b307 ch9p51b308)) (segMerge ch9p51b309 (segMerge ch9p51b310 ch9p51b311)))
end A5.Interval.Seven

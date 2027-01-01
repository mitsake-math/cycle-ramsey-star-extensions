import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p54b324:Segment (check step 8 lev8 lev9) 41472 41600:=segChecked (a:=41472) (c:=128) (by decide +kernel)
private theorem ch9p54b325:Segment (check step 8 lev8 lev9) 41600 41728:=segChecked (a:=41600) (c:=128) (by decide +kernel)
private theorem ch9p54b326:Segment (check step 8 lev8 lev9) 41728 41856:=segChecked (a:=41728) (c:=128) (by decide +kernel)
private theorem ch9p54b327:Segment (check step 8 lev8 lev9) 41856 41984:=segChecked (a:=41856) (c:=128) (by decide +kernel)
private theorem ch9p54b328:Segment (check step 8 lev8 lev9) 41984 42112:=segChecked (a:=41984) (c:=128) (by decide +kernel)
private theorem ch9p54b329:Segment (check step 8 lev8 lev9) 42112 42240:=segChecked (a:=42112) (c:=128) (by decide +kernel)
theorem ch9p54:Segment (check step 8 lev8 lev9) 41472 42240:=(segMerge (segMerge ch9p54b324 (segMerge ch9p54b325 ch9p54b326)) (segMerge ch9p54b327 (segMerge ch9p54b328 ch9p54b329)))
end A5.Interval.Seven

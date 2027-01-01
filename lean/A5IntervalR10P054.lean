import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p54b324:Segment (check step 9 lev9 lev10) 41472 41600:=segChecked (a:=41472) (c:=128) (by decide +kernel)
private theorem ch10p54b325:Segment (check step 9 lev9 lev10) 41600 41728:=segChecked (a:=41600) (c:=128) (by decide +kernel)
private theorem ch10p54b326:Segment (check step 9 lev9 lev10) 41728 41856:=segChecked (a:=41728) (c:=128) (by decide +kernel)
private theorem ch10p54b327:Segment (check step 9 lev9 lev10) 41856 41984:=segChecked (a:=41856) (c:=128) (by decide +kernel)
private theorem ch10p54b328:Segment (check step 9 lev9 lev10) 41984 42112:=segChecked (a:=41984) (c:=128) (by decide +kernel)
private theorem ch10p54b329:Segment (check step 9 lev9 lev10) 42112 42240:=segChecked (a:=42112) (c:=128) (by decide +kernel)
theorem ch10p54:Segment (check step 9 lev9 lev10) 41472 42240:=(segMerge (segMerge ch10p54b324 (segMerge ch10p54b325 ch10p54b326)) (segMerge ch10p54b327 (segMerge ch10p54b328 ch10p54b329)))
end A5.Interval.Seven

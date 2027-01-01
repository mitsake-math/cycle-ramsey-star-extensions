import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p54b324:Segment (check step 6 lev6 lev7) 41472 41600:=segChecked (a:=41472) (c:=128) (by decide +kernel)
private theorem ch7p54b325:Segment (check step 6 lev6 lev7) 41600 41728:=segChecked (a:=41600) (c:=128) (by decide +kernel)
private theorem ch7p54b326:Segment (check step 6 lev6 lev7) 41728 41856:=segChecked (a:=41728) (c:=128) (by decide +kernel)
private theorem ch7p54b327:Segment (check step 6 lev6 lev7) 41856 41984:=segChecked (a:=41856) (c:=128) (by decide +kernel)
private theorem ch7p54b328:Segment (check step 6 lev6 lev7) 41984 42112:=segChecked (a:=41984) (c:=128) (by decide +kernel)
private theorem ch7p54b329:Segment (check step 6 lev6 lev7) 42112 42240:=segChecked (a:=42112) (c:=128) (by decide +kernel)
theorem ch7p54:Segment (check step 6 lev6 lev7) 41472 42240:=(segMerge (segMerge ch7p54b324 (segMerge ch7p54b325 ch7p54b326)) (segMerge ch7p54b327 (segMerge ch7p54b328 ch7p54b329)))
end A5.Interval.Seven

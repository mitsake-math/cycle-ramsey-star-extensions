import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p69b414:Segment (check step 6 lev6 lev7) 52992 53120:=segChecked (a:=52992) (c:=128) (by decide +kernel)
private theorem ch7p69b415:Segment (check step 6 lev6 lev7) 53120 53248:=segChecked (a:=53120) (c:=128) (by decide +kernel)
private theorem ch7p69b416:Segment (check step 6 lev6 lev7) 53248 53376:=segChecked (a:=53248) (c:=128) (by decide +kernel)
private theorem ch7p69b417:Segment (check step 6 lev6 lev7) 53376 53504:=segChecked (a:=53376) (c:=128) (by decide +kernel)
private theorem ch7p69b418:Segment (check step 6 lev6 lev7) 53504 53613:=segChecked (a:=53504) (c:=109) (by decide +kernel)
theorem ch7p69:Segment (check step 6 lev6 lev7) 52992 53613:=(segMerge (segMerge ch7p69b414 ch7p69b415) (segMerge ch7p69b416 (segMerge ch7p69b417 ch7p69b418)))
end A5.Interval.Seven

import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p56b336:Segment (check step 9 lev9 lev10) 43008 43136:=segChecked (a:=43008) (c:=128) (by decide +kernel)
private theorem ch10p56b337:Segment (check step 9 lev9 lev10) 43136 43264:=segChecked (a:=43136) (c:=128) (by decide +kernel)
private theorem ch10p56b338:Segment (check step 9 lev9 lev10) 43264 43392:=segChecked (a:=43264) (c:=128) (by decide +kernel)
private theorem ch10p56b339:Segment (check step 9 lev9 lev10) 43392 43520:=segChecked (a:=43392) (c:=128) (by decide +kernel)
private theorem ch10p56b340:Segment (check step 9 lev9 lev10) 43520 43648:=segChecked (a:=43520) (c:=128) (by decide +kernel)
private theorem ch10p56b341:Segment (check step 9 lev9 lev10) 43648 43706:=segChecked (a:=43648) (c:=58) (by decide +kernel)
theorem ch10p56:Segment (check step 9 lev9 lev10) 43008 43706:=(segMerge (segMerge ch10p56b336 (segMerge ch10p56b337 ch10p56b338)) (segMerge ch10p56b339 (segMerge ch10p56b340 ch10p56b341)))
end A5.Interval.Seven

import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p57b342:Segment (check step 6 lev6 lev7) 43776 43904:=segChecked (a:=43776) (c:=128) (by decide +kernel)
private theorem ch7p57b343:Segment (check step 6 lev6 lev7) 43904 44032:=segChecked (a:=43904) (c:=128) (by decide +kernel)
private theorem ch7p57b344:Segment (check step 6 lev6 lev7) 44032 44160:=segChecked (a:=44032) (c:=128) (by decide +kernel)
private theorem ch7p57b345:Segment (check step 6 lev6 lev7) 44160 44288:=segChecked (a:=44160) (c:=128) (by decide +kernel)
private theorem ch7p57b346:Segment (check step 6 lev6 lev7) 44288 44416:=segChecked (a:=44288) (c:=128) (by decide +kernel)
private theorem ch7p57b347:Segment (check step 6 lev6 lev7) 44416 44544:=segChecked (a:=44416) (c:=128) (by decide +kernel)
theorem ch7p57:Segment (check step 6 lev6 lev7) 43776 44544:=(segMerge (segMerge ch7p57b342 (segMerge ch7p57b343 ch7p57b344)) (segMerge ch7p57b345 (segMerge ch7p57b346 ch7p57b347)))
end A5.Interval.Seven

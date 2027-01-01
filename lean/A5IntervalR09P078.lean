import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p78b468:Segment (check step 8 lev8 lev9) 59904 60032:=segChecked (a:=59904) (c:=128) (by decide +kernel)
private theorem ch9p78b469:Segment (check step 8 lev8 lev9) 60032 60160:=segChecked (a:=60032) (c:=128) (by decide +kernel)
private theorem ch9p78b470:Segment (check step 8 lev8 lev9) 60160 60288:=segChecked (a:=60160) (c:=128) (by decide +kernel)
private theorem ch9p78b471:Segment (check step 8 lev8 lev9) 60288 60416:=segChecked (a:=60288) (c:=128) (by decide +kernel)
private theorem ch9p78b472:Segment (check step 8 lev8 lev9) 60416 60544:=segChecked (a:=60416) (c:=128) (by decide +kernel)
private theorem ch9p78b473:Segment (check step 8 lev8 lev9) 60544 60672:=segChecked (a:=60544) (c:=128) (by decide +kernel)
theorem ch9p78:Segment (check step 8 lev8 lev9) 59904 60672:=(segMerge (segMerge ch9p78b468 (segMerge ch9p78b469 ch9p78b470)) (segMerge ch9p78b471 (segMerge ch9p78b472 ch9p78b473)))
end A5.Interval.Seven

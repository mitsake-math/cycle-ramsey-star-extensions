import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p78b468:Segment (check step 7 lev7 lev8) 59904 60032:=segChecked (a:=59904) (c:=128) (by decide +kernel)
private theorem ch8p78b469:Segment (check step 7 lev7 lev8) 60032 60160:=segChecked (a:=60032) (c:=128) (by decide +kernel)
private theorem ch8p78b470:Segment (check step 7 lev7 lev8) 60160 60288:=segChecked (a:=60160) (c:=128) (by decide +kernel)
private theorem ch8p78b471:Segment (check step 7 lev7 lev8) 60288 60416:=segChecked (a:=60288) (c:=128) (by decide +kernel)
private theorem ch8p78b472:Segment (check step 7 lev7 lev8) 60416 60544:=segChecked (a:=60416) (c:=128) (by decide +kernel)
private theorem ch8p78b473:Segment (check step 7 lev7 lev8) 60544 60672:=segChecked (a:=60544) (c:=128) (by decide +kernel)
theorem ch8p78:Segment (check step 7 lev7 lev8) 59904 60672:=(segMerge (segMerge ch8p78b468 (segMerge ch8p78b469 ch8p78b470)) (segMerge ch8p78b471 (segMerge ch8p78b472 ch8p78b473)))
end A5.Interval.Seven

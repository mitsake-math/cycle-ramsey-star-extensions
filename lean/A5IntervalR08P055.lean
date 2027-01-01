import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p55b330:Segment (check step 7 lev7 lev8) 42240 42368:=segChecked (a:=42240) (c:=128) (by decide +kernel)
private theorem ch8p55b331:Segment (check step 7 lev7 lev8) 42368 42496:=segChecked (a:=42368) (c:=128) (by decide +kernel)
private theorem ch8p55b332:Segment (check step 7 lev7 lev8) 42496 42624:=segChecked (a:=42496) (c:=128) (by decide +kernel)
private theorem ch8p55b333:Segment (check step 7 lev7 lev8) 42624 42752:=segChecked (a:=42624) (c:=128) (by decide +kernel)
private theorem ch8p55b334:Segment (check step 7 lev7 lev8) 42752 42880:=segChecked (a:=42752) (c:=128) (by decide +kernel)
private theorem ch8p55b335:Segment (check step 7 lev7 lev8) 42880 43008:=segChecked (a:=42880) (c:=128) (by decide +kernel)
theorem ch8p55:Segment (check step 7 lev7 lev8) 42240 43008:=(segMerge (segMerge ch8p55b330 (segMerge ch8p55b331 ch8p55b332)) (segMerge ch8p55b333 (segMerge ch8p55b334 ch8p55b335)))
end A5.Interval.Seven

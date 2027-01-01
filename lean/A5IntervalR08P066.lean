import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p66b396:Segment (check step 7 lev7 lev8) 50688 50816:=segChecked (a:=50688) (c:=128) (by decide +kernel)
private theorem ch8p66b397:Segment (check step 7 lev7 lev8) 50816 50944:=segChecked (a:=50816) (c:=128) (by decide +kernel)
private theorem ch8p66b398:Segment (check step 7 lev7 lev8) 50944 51072:=segChecked (a:=50944) (c:=128) (by decide +kernel)
private theorem ch8p66b399:Segment (check step 7 lev7 lev8) 51072 51200:=segChecked (a:=51072) (c:=128) (by decide +kernel)
private theorem ch8p66b400:Segment (check step 7 lev7 lev8) 51200 51328:=segChecked (a:=51200) (c:=128) (by decide +kernel)
private theorem ch8p66b401:Segment (check step 7 lev7 lev8) 51328 51456:=segChecked (a:=51328) (c:=128) (by decide +kernel)
theorem ch8p66:Segment (check step 7 lev7 lev8) 50688 51456:=(segMerge (segMerge ch8p66b396 (segMerge ch8p66b397 ch8p66b398)) (segMerge ch8p66b399 (segMerge ch8p66b400 ch8p66b401)))
end A5.Interval.Seven

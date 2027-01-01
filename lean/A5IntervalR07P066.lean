import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p66b396:Segment (check step 6 lev6 lev7) 50688 50816:=segChecked (a:=50688) (c:=128) (by decide +kernel)
private theorem ch7p66b397:Segment (check step 6 lev6 lev7) 50816 50944:=segChecked (a:=50816) (c:=128) (by decide +kernel)
private theorem ch7p66b398:Segment (check step 6 lev6 lev7) 50944 51072:=segChecked (a:=50944) (c:=128) (by decide +kernel)
private theorem ch7p66b399:Segment (check step 6 lev6 lev7) 51072 51200:=segChecked (a:=51072) (c:=128) (by decide +kernel)
private theorem ch7p66b400:Segment (check step 6 lev6 lev7) 51200 51328:=segChecked (a:=51200) (c:=128) (by decide +kernel)
private theorem ch7p66b401:Segment (check step 6 lev6 lev7) 51328 51456:=segChecked (a:=51328) (c:=128) (by decide +kernel)
theorem ch7p66:Segment (check step 6 lev6 lev7) 50688 51456:=(segMerge (segMerge ch7p66b396 (segMerge ch7p66b397 ch7p66b398)) (segMerge ch7p66b399 (segMerge ch7p66b400 ch7p66b401)))
end A5.Interval.Seven

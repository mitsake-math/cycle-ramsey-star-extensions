import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p82b492:Segment (check step 7 lev7 lev8) 62976 63104:=segChecked (a:=62976) (c:=128) (by decide +kernel)
private theorem ch8p82b493:Segment (check step 7 lev7 lev8) 63104 63232:=segChecked (a:=63104) (c:=128) (by decide +kernel)
private theorem ch8p82b494:Segment (check step 7 lev7 lev8) 63232 63360:=segChecked (a:=63232) (c:=128) (by decide +kernel)
private theorem ch8p82b495:Segment (check step 7 lev7 lev8) 63360 63488:=segChecked (a:=63360) (c:=128) (by decide +kernel)
private theorem ch8p82b496:Segment (check step 7 lev7 lev8) 63488 63616:=segChecked (a:=63488) (c:=128) (by decide +kernel)
private theorem ch8p82b497:Segment (check step 7 lev7 lev8) 63616 63744:=segChecked (a:=63616) (c:=128) (by decide +kernel)
theorem ch8p82:Segment (check step 7 lev7 lev8) 62976 63744:=(segMerge (segMerge ch8p82b492 (segMerge ch8p82b493 ch8p82b494)) (segMerge ch8p82b495 (segMerge ch8p82b496 ch8p82b497)))
end A5.Interval.Seven

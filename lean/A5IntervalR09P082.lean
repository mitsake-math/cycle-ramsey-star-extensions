import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p82b492:Segment (check step 8 lev8 lev9) 62976 63104:=segChecked (a:=62976) (c:=128) (by decide +kernel)
private theorem ch9p82b493:Segment (check step 8 lev8 lev9) 63104 63232:=segChecked (a:=63104) (c:=128) (by decide +kernel)
private theorem ch9p82b494:Segment (check step 8 lev8 lev9) 63232 63360:=segChecked (a:=63232) (c:=128) (by decide +kernel)
private theorem ch9p82b495:Segment (check step 8 lev8 lev9) 63360 63488:=segChecked (a:=63360) (c:=128) (by decide +kernel)
private theorem ch9p82b496:Segment (check step 8 lev8 lev9) 63488 63616:=segChecked (a:=63488) (c:=128) (by decide +kernel)
private theorem ch9p82b497:Segment (check step 8 lev8 lev9) 63616 63744:=segChecked (a:=63616) (c:=128) (by decide +kernel)
theorem ch9p82:Segment (check step 8 lev8 lev9) 62976 63744:=(segMerge (segMerge ch9p82b492 (segMerge ch9p82b493 ch9p82b494)) (segMerge ch9p82b495 (segMerge ch9p82b496 ch9p82b497)))
end A5.Interval.Seven

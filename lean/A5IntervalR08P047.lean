import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p47b282:Segment (check step 7 lev7 lev8) 36096 36224:=segChecked (a:=36096) (c:=128) (by decide +kernel)
private theorem ch8p47b283:Segment (check step 7 lev7 lev8) 36224 36352:=segChecked (a:=36224) (c:=128) (by decide +kernel)
private theorem ch8p47b284:Segment (check step 7 lev7 lev8) 36352 36480:=segChecked (a:=36352) (c:=128) (by decide +kernel)
private theorem ch8p47b285:Segment (check step 7 lev7 lev8) 36480 36608:=segChecked (a:=36480) (c:=128) (by decide +kernel)
private theorem ch8p47b286:Segment (check step 7 lev7 lev8) 36608 36736:=segChecked (a:=36608) (c:=128) (by decide +kernel)
private theorem ch8p47b287:Segment (check step 7 lev7 lev8) 36736 36864:=segChecked (a:=36736) (c:=128) (by decide +kernel)
theorem ch8p47:Segment (check step 7 lev7 lev8) 36096 36864:=(segMerge (segMerge ch8p47b282 (segMerge ch8p47b283 ch8p47b284)) (segMerge ch8p47b285 (segMerge ch8p47b286 ch8p47b287)))
end A5.Interval.Seven

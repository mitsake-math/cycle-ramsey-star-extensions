import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p47b282:Segment (check step 8 lev8 lev9) 36096 36224:=segChecked (a:=36096) (c:=128) (by decide +kernel)
private theorem ch9p47b283:Segment (check step 8 lev8 lev9) 36224 36352:=segChecked (a:=36224) (c:=128) (by decide +kernel)
private theorem ch9p47b284:Segment (check step 8 lev8 lev9) 36352 36480:=segChecked (a:=36352) (c:=128) (by decide +kernel)
private theorem ch9p47b285:Segment (check step 8 lev8 lev9) 36480 36608:=segChecked (a:=36480) (c:=128) (by decide +kernel)
private theorem ch9p47b286:Segment (check step 8 lev8 lev9) 36608 36736:=segChecked (a:=36608) (c:=128) (by decide +kernel)
private theorem ch9p47b287:Segment (check step 8 lev8 lev9) 36736 36864:=segChecked (a:=36736) (c:=128) (by decide +kernel)
theorem ch9p47:Segment (check step 8 lev8 lev9) 36096 36864:=(segMerge (segMerge ch9p47b282 (segMerge ch9p47b283 ch9p47b284)) (segMerge ch9p47b285 (segMerge ch9p47b286 ch9p47b287)))
end A5.Interval.Seven

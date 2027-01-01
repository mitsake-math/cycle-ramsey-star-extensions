import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p26b156:Segment (check step 8 lev8 lev9) 19968 20096:=segChecked (a:=19968) (c:=128) (by decide +kernel)
private theorem ch9p26b157:Segment (check step 8 lev8 lev9) 20096 20224:=segChecked (a:=20096) (c:=128) (by decide +kernel)
private theorem ch9p26b158:Segment (check step 8 lev8 lev9) 20224 20352:=segChecked (a:=20224) (c:=128) (by decide +kernel)
private theorem ch9p26b159:Segment (check step 8 lev8 lev9) 20352 20480:=segChecked (a:=20352) (c:=128) (by decide +kernel)
private theorem ch9p26b160:Segment (check step 8 lev8 lev9) 20480 20608:=segChecked (a:=20480) (c:=128) (by decide +kernel)
private theorem ch9p26b161:Segment (check step 8 lev8 lev9) 20608 20736:=segChecked (a:=20608) (c:=128) (by decide +kernel)
theorem ch9p26:Segment (check step 8 lev8 lev9) 19968 20736:=(segMerge (segMerge ch9p26b156 (segMerge ch9p26b157 ch9p26b158)) (segMerge ch9p26b159 (segMerge ch9p26b160 ch9p26b161)))
end A5.Interval.Seven

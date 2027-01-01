import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p42b252:Segment (check step 8 lev8 lev9) 32256 32384:=segChecked (a:=32256) (c:=128) (by decide +kernel)
private theorem ch9p42b253:Segment (check step 8 lev8 lev9) 32384 32512:=segChecked (a:=32384) (c:=128) (by decide +kernel)
private theorem ch9p42b254:Segment (check step 8 lev8 lev9) 32512 32640:=segChecked (a:=32512) (c:=128) (by decide +kernel)
private theorem ch9p42b255:Segment (check step 8 lev8 lev9) 32640 32768:=segChecked (a:=32640) (c:=128) (by decide +kernel)
private theorem ch9p42b256:Segment (check step 8 lev8 lev9) 32768 32896:=segChecked (a:=32768) (c:=128) (by decide +kernel)
private theorem ch9p42b257:Segment (check step 8 lev8 lev9) 32896 33024:=segChecked (a:=32896) (c:=128) (by decide +kernel)
theorem ch9p42:Segment (check step 8 lev8 lev9) 32256 33024:=(segMerge (segMerge ch9p42b252 (segMerge ch9p42b253 ch9p42b254)) (segMerge ch9p42b255 (segMerge ch9p42b256 ch9p42b257)))
end A5.Interval.Seven

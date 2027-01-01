import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p42b252:Segment (check step 7 lev7 lev8) 32256 32384:=segChecked (a:=32256) (c:=128) (by decide +kernel)
private theorem ch8p42b253:Segment (check step 7 lev7 lev8) 32384 32512:=segChecked (a:=32384) (c:=128) (by decide +kernel)
private theorem ch8p42b254:Segment (check step 7 lev7 lev8) 32512 32640:=segChecked (a:=32512) (c:=128) (by decide +kernel)
private theorem ch8p42b255:Segment (check step 7 lev7 lev8) 32640 32768:=segChecked (a:=32640) (c:=128) (by decide +kernel)
private theorem ch8p42b256:Segment (check step 7 lev7 lev8) 32768 32896:=segChecked (a:=32768) (c:=128) (by decide +kernel)
private theorem ch8p42b257:Segment (check step 7 lev7 lev8) 32896 33024:=segChecked (a:=32896) (c:=128) (by decide +kernel)
theorem ch8p42:Segment (check step 7 lev7 lev8) 32256 33024:=(segMerge (segMerge ch8p42b252 (segMerge ch8p42b253 ch8p42b254)) (segMerge ch8p42b255 (segMerge ch8p42b256 ch8p42b257)))
end A5.Interval.Seven

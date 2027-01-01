import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p40b240:Segment (check step 7 lev7 lev8) 30720 30848:=segChecked (a:=30720) (c:=128) (by decide +kernel)
private theorem ch8p40b241:Segment (check step 7 lev7 lev8) 30848 30976:=segChecked (a:=30848) (c:=128) (by decide +kernel)
private theorem ch8p40b242:Segment (check step 7 lev7 lev8) 30976 31104:=segChecked (a:=30976) (c:=128) (by decide +kernel)
private theorem ch8p40b243:Segment (check step 7 lev7 lev8) 31104 31232:=segChecked (a:=31104) (c:=128) (by decide +kernel)
private theorem ch8p40b244:Segment (check step 7 lev7 lev8) 31232 31360:=segChecked (a:=31232) (c:=128) (by decide +kernel)
private theorem ch8p40b245:Segment (check step 7 lev7 lev8) 31360 31488:=segChecked (a:=31360) (c:=128) (by decide +kernel)
theorem ch8p40:Segment (check step 7 lev7 lev8) 30720 31488:=(segMerge (segMerge ch8p40b240 (segMerge ch8p40b241 ch8p40b242)) (segMerge ch8p40b243 (segMerge ch8p40b244 ch8p40b245)))
end A5.Interval.Seven

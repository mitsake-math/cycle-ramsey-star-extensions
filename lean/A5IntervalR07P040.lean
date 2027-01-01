import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p40b240:Segment (check step 6 lev6 lev7) 30720 30848:=segChecked (a:=30720) (c:=128) (by decide +kernel)
private theorem ch7p40b241:Segment (check step 6 lev6 lev7) 30848 30976:=segChecked (a:=30848) (c:=128) (by decide +kernel)
private theorem ch7p40b242:Segment (check step 6 lev6 lev7) 30976 31104:=segChecked (a:=30976) (c:=128) (by decide +kernel)
private theorem ch7p40b243:Segment (check step 6 lev6 lev7) 31104 31232:=segChecked (a:=31104) (c:=128) (by decide +kernel)
private theorem ch7p40b244:Segment (check step 6 lev6 lev7) 31232 31360:=segChecked (a:=31232) (c:=128) (by decide +kernel)
private theorem ch7p40b245:Segment (check step 6 lev6 lev7) 31360 31488:=segChecked (a:=31360) (c:=128) (by decide +kernel)
theorem ch7p40:Segment (check step 6 lev6 lev7) 30720 31488:=(segMerge (segMerge ch7p40b240 (segMerge ch7p40b241 ch7p40b242)) (segMerge ch7p40b243 (segMerge ch7p40b244 ch7p40b245)))
end A5.Interval.Seven

import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p40b240:Segment (check step 9 lev9 lev10) 30720 30848:=segChecked (a:=30720) (c:=128) (by decide +kernel)
private theorem ch10p40b241:Segment (check step 9 lev9 lev10) 30848 30976:=segChecked (a:=30848) (c:=128) (by decide +kernel)
private theorem ch10p40b242:Segment (check step 9 lev9 lev10) 30976 31104:=segChecked (a:=30976) (c:=128) (by decide +kernel)
private theorem ch10p40b243:Segment (check step 9 lev9 lev10) 31104 31232:=segChecked (a:=31104) (c:=128) (by decide +kernel)
private theorem ch10p40b244:Segment (check step 9 lev9 lev10) 31232 31360:=segChecked (a:=31232) (c:=128) (by decide +kernel)
private theorem ch10p40b245:Segment (check step 9 lev9 lev10) 31360 31488:=segChecked (a:=31360) (c:=128) (by decide +kernel)
theorem ch10p40:Segment (check step 9 lev9 lev10) 30720 31488:=(segMerge (segMerge ch10p40b240 (segMerge ch10p40b241 ch10p40b242)) (segMerge ch10p40b243 (segMerge ch10p40b244 ch10p40b245)))
end A5.Interval.Seven

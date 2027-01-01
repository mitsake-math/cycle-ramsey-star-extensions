import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p14b84:Segment (check step 9 lev9 lev10) 10752 10880:=segChecked (a:=10752) (c:=128) (by decide +kernel)
private theorem ch10p14b85:Segment (check step 9 lev9 lev10) 10880 11008:=segChecked (a:=10880) (c:=128) (by decide +kernel)
private theorem ch10p14b86:Segment (check step 9 lev9 lev10) 11008 11136:=segChecked (a:=11008) (c:=128) (by decide +kernel)
private theorem ch10p14b87:Segment (check step 9 lev9 lev10) 11136 11264:=segChecked (a:=11136) (c:=128) (by decide +kernel)
private theorem ch10p14b88:Segment (check step 9 lev9 lev10) 11264 11392:=segChecked (a:=11264) (c:=128) (by decide +kernel)
private theorem ch10p14b89:Segment (check step 9 lev9 lev10) 11392 11520:=segChecked (a:=11392) (c:=128) (by decide +kernel)
theorem ch10p14:Segment (check step 9 lev9 lev10) 10752 11520:=(segMerge (segMerge ch10p14b84 (segMerge ch10p14b85 ch10p14b86)) (segMerge ch10p14b87 (segMerge ch10p14b88 ch10p14b89)))
end A5.Interval.Seven

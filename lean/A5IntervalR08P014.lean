import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p14b84:Segment (check step 7 lev7 lev8) 10752 10880:=segChecked (a:=10752) (c:=128) (by decide +kernel)
private theorem ch8p14b85:Segment (check step 7 lev7 lev8) 10880 11008:=segChecked (a:=10880) (c:=128) (by decide +kernel)
private theorem ch8p14b86:Segment (check step 7 lev7 lev8) 11008 11136:=segChecked (a:=11008) (c:=128) (by decide +kernel)
private theorem ch8p14b87:Segment (check step 7 lev7 lev8) 11136 11264:=segChecked (a:=11136) (c:=128) (by decide +kernel)
private theorem ch8p14b88:Segment (check step 7 lev7 lev8) 11264 11392:=segChecked (a:=11264) (c:=128) (by decide +kernel)
private theorem ch8p14b89:Segment (check step 7 lev7 lev8) 11392 11520:=segChecked (a:=11392) (c:=128) (by decide +kernel)
theorem ch8p14:Segment (check step 7 lev7 lev8) 10752 11520:=(segMerge (segMerge ch8p14b84 (segMerge ch8p14b85 ch8p14b86)) (segMerge ch8p14b87 (segMerge ch8p14b88 ch8p14b89)))
end A5.Interval.Seven

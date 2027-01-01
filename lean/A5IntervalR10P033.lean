import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p33b198:Segment (check step 9 lev9 lev10) 25344 25472:=segChecked (a:=25344) (c:=128) (by decide +kernel)
private theorem ch10p33b199:Segment (check step 9 lev9 lev10) 25472 25600:=segChecked (a:=25472) (c:=128) (by decide +kernel)
private theorem ch10p33b200:Segment (check step 9 lev9 lev10) 25600 25728:=segChecked (a:=25600) (c:=128) (by decide +kernel)
private theorem ch10p33b201:Segment (check step 9 lev9 lev10) 25728 25856:=segChecked (a:=25728) (c:=128) (by decide +kernel)
private theorem ch10p33b202:Segment (check step 9 lev9 lev10) 25856 25984:=segChecked (a:=25856) (c:=128) (by decide +kernel)
private theorem ch10p33b203:Segment (check step 9 lev9 lev10) 25984 26112:=segChecked (a:=25984) (c:=128) (by decide +kernel)
theorem ch10p33:Segment (check step 9 lev9 lev10) 25344 26112:=(segMerge (segMerge ch10p33b198 (segMerge ch10p33b199 ch10p33b200)) (segMerge ch10p33b201 (segMerge ch10p33b202 ch10p33b203)))
end A5.Interval.Seven

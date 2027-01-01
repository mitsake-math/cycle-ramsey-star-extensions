import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p33b198:Segment (check step 7 lev7 lev8) 25344 25472:=segChecked (a:=25344) (c:=128) (by decide +kernel)
private theorem ch8p33b199:Segment (check step 7 lev7 lev8) 25472 25600:=segChecked (a:=25472) (c:=128) (by decide +kernel)
private theorem ch8p33b200:Segment (check step 7 lev7 lev8) 25600 25728:=segChecked (a:=25600) (c:=128) (by decide +kernel)
private theorem ch8p33b201:Segment (check step 7 lev7 lev8) 25728 25856:=segChecked (a:=25728) (c:=128) (by decide +kernel)
private theorem ch8p33b202:Segment (check step 7 lev7 lev8) 25856 25984:=segChecked (a:=25856) (c:=128) (by decide +kernel)
private theorem ch8p33b203:Segment (check step 7 lev7 lev8) 25984 26112:=segChecked (a:=25984) (c:=128) (by decide +kernel)
theorem ch8p33:Segment (check step 7 lev7 lev8) 25344 26112:=(segMerge (segMerge ch8p33b198 (segMerge ch8p33b199 ch8p33b200)) (segMerge ch8p33b201 (segMerge ch8p33b202 ch8p33b203)))
end A5.Interval.Seven

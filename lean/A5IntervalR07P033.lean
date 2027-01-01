import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p33b198:Segment (check step 6 lev6 lev7) 25344 25472:=segChecked (a:=25344) (c:=128) (by decide +kernel)
private theorem ch7p33b199:Segment (check step 6 lev6 lev7) 25472 25600:=segChecked (a:=25472) (c:=128) (by decide +kernel)
private theorem ch7p33b200:Segment (check step 6 lev6 lev7) 25600 25728:=segChecked (a:=25600) (c:=128) (by decide +kernel)
private theorem ch7p33b201:Segment (check step 6 lev6 lev7) 25728 25856:=segChecked (a:=25728) (c:=128) (by decide +kernel)
private theorem ch7p33b202:Segment (check step 6 lev6 lev7) 25856 25984:=segChecked (a:=25856) (c:=128) (by decide +kernel)
private theorem ch7p33b203:Segment (check step 6 lev6 lev7) 25984 26112:=segChecked (a:=25984) (c:=128) (by decide +kernel)
theorem ch7p33:Segment (check step 6 lev6 lev7) 25344 26112:=(segMerge (segMerge ch7p33b198 (segMerge ch7p33b199 ch7p33b200)) (segMerge ch7p33b201 (segMerge ch7p33b202 ch7p33b203)))
end A5.Interval.Seven

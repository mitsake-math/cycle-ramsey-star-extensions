import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p30b180:Segment (check step 6 lev6 lev7) 23040 23168:=segChecked (a:=23040) (c:=128) (by decide +kernel)
private theorem ch7p30b181:Segment (check step 6 lev6 lev7) 23168 23296:=segChecked (a:=23168) (c:=128) (by decide +kernel)
private theorem ch7p30b182:Segment (check step 6 lev6 lev7) 23296 23424:=segChecked (a:=23296) (c:=128) (by decide +kernel)
private theorem ch7p30b183:Segment (check step 6 lev6 lev7) 23424 23552:=segChecked (a:=23424) (c:=128) (by decide +kernel)
private theorem ch7p30b184:Segment (check step 6 lev6 lev7) 23552 23680:=segChecked (a:=23552) (c:=128) (by decide +kernel)
private theorem ch7p30b185:Segment (check step 6 lev6 lev7) 23680 23808:=segChecked (a:=23680) (c:=128) (by decide +kernel)
theorem ch7p30:Segment (check step 6 lev6 lev7) 23040 23808:=(segMerge (segMerge ch7p30b180 (segMerge ch7p30b181 ch7p30b182)) (segMerge ch7p30b183 (segMerge ch7p30b184 ch7p30b185)))
end A5.Interval.Seven

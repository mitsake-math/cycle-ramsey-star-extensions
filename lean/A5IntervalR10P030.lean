import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p30b180:Segment (check step 9 lev9 lev10) 23040 23168:=segChecked (a:=23040) (c:=128) (by decide +kernel)
private theorem ch10p30b181:Segment (check step 9 lev9 lev10) 23168 23296:=segChecked (a:=23168) (c:=128) (by decide +kernel)
private theorem ch10p30b182:Segment (check step 9 lev9 lev10) 23296 23424:=segChecked (a:=23296) (c:=128) (by decide +kernel)
private theorem ch10p30b183:Segment (check step 9 lev9 lev10) 23424 23552:=segChecked (a:=23424) (c:=128) (by decide +kernel)
private theorem ch10p30b184:Segment (check step 9 lev9 lev10) 23552 23680:=segChecked (a:=23552) (c:=128) (by decide +kernel)
private theorem ch10p30b185:Segment (check step 9 lev9 lev10) 23680 23808:=segChecked (a:=23680) (c:=128) (by decide +kernel)
theorem ch10p30:Segment (check step 9 lev9 lev10) 23040 23808:=(segMerge (segMerge ch10p30b180 (segMerge ch10p30b181 ch10p30b182)) (segMerge ch10p30b183 (segMerge ch10p30b184 ch10p30b185)))
end A5.Interval.Seven

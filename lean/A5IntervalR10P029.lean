import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p29b174:Segment (check step 9 lev9 lev10) 22272 22400:=segChecked (a:=22272) (c:=128) (by decide +kernel)
private theorem ch10p29b175:Segment (check step 9 lev9 lev10) 22400 22528:=segChecked (a:=22400) (c:=128) (by decide +kernel)
private theorem ch10p29b176:Segment (check step 9 lev9 lev10) 22528 22656:=segChecked (a:=22528) (c:=128) (by decide +kernel)
private theorem ch10p29b177:Segment (check step 9 lev9 lev10) 22656 22784:=segChecked (a:=22656) (c:=128) (by decide +kernel)
private theorem ch10p29b178:Segment (check step 9 lev9 lev10) 22784 22912:=segChecked (a:=22784) (c:=128) (by decide +kernel)
private theorem ch10p29b179:Segment (check step 9 lev9 lev10) 22912 23040:=segChecked (a:=22912) (c:=128) (by decide +kernel)
theorem ch10p29:Segment (check step 9 lev9 lev10) 22272 23040:=(segMerge (segMerge ch10p29b174 (segMerge ch10p29b175 ch10p29b176)) (segMerge ch10p29b177 (segMerge ch10p29b178 ch10p29b179)))
end A5.Interval.Seven

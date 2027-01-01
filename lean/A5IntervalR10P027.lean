import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p27b162:Segment (check step 9 lev9 lev10) 20736 20864:=segChecked (a:=20736) (c:=128) (by decide +kernel)
private theorem ch10p27b163:Segment (check step 9 lev9 lev10) 20864 20992:=segChecked (a:=20864) (c:=128) (by decide +kernel)
private theorem ch10p27b164:Segment (check step 9 lev9 lev10) 20992 21120:=segChecked (a:=20992) (c:=128) (by decide +kernel)
private theorem ch10p27b165:Segment (check step 9 lev9 lev10) 21120 21248:=segChecked (a:=21120) (c:=128) (by decide +kernel)
private theorem ch10p27b166:Segment (check step 9 lev9 lev10) 21248 21376:=segChecked (a:=21248) (c:=128) (by decide +kernel)
private theorem ch10p27b167:Segment (check step 9 lev9 lev10) 21376 21504:=segChecked (a:=21376) (c:=128) (by decide +kernel)
theorem ch10p27:Segment (check step 9 lev9 lev10) 20736 21504:=(segMerge (segMerge ch10p27b162 (segMerge ch10p27b163 ch10p27b164)) (segMerge ch10p27b165 (segMerge ch10p27b166 ch10p27b167)))
end A5.Interval.Seven

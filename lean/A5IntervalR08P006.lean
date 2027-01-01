import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p6b36:Segment (check step 7 lev7 lev8) 4608 4736:=segChecked (a:=4608) (c:=128) (by decide +kernel)
private theorem ch8p6b37:Segment (check step 7 lev7 lev8) 4736 4864:=segChecked (a:=4736) (c:=128) (by decide +kernel)
private theorem ch8p6b38:Segment (check step 7 lev7 lev8) 4864 4992:=segChecked (a:=4864) (c:=128) (by decide +kernel)
private theorem ch8p6b39:Segment (check step 7 lev7 lev8) 4992 5120:=segChecked (a:=4992) (c:=128) (by decide +kernel)
private theorem ch8p6b40:Segment (check step 7 lev7 lev8) 5120 5248:=segChecked (a:=5120) (c:=128) (by decide +kernel)
private theorem ch8p6b41:Segment (check step 7 lev7 lev8) 5248 5376:=segChecked (a:=5248) (c:=128) (by decide +kernel)
theorem ch8p6:Segment (check step 7 lev7 lev8) 4608 5376:=(segMerge (segMerge ch8p6b36 (segMerge ch8p6b37 ch8p6b38)) (segMerge ch8p6b39 (segMerge ch8p6b40 ch8p6b41)))
end A5.Interval.Seven

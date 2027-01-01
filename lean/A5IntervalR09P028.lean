import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p28b168:Segment (check step 8 lev8 lev9) 21504 21632:=segChecked (a:=21504) (c:=128) (by decide +kernel)
private theorem ch9p28b169:Segment (check step 8 lev8 lev9) 21632 21760:=segChecked (a:=21632) (c:=128) (by decide +kernel)
private theorem ch9p28b170:Segment (check step 8 lev8 lev9) 21760 21888:=segChecked (a:=21760) (c:=128) (by decide +kernel)
private theorem ch9p28b171:Segment (check step 8 lev8 lev9) 21888 22016:=segChecked (a:=21888) (c:=128) (by decide +kernel)
private theorem ch9p28b172:Segment (check step 8 lev8 lev9) 22016 22144:=segChecked (a:=22016) (c:=128) (by decide +kernel)
private theorem ch9p28b173:Segment (check step 8 lev8 lev9) 22144 22272:=segChecked (a:=22144) (c:=128) (by decide +kernel)
theorem ch9p28:Segment (check step 8 lev8 lev9) 21504 22272:=(segMerge (segMerge ch9p28b168 (segMerge ch9p28b169 ch9p28b170)) (segMerge ch9p28b171 (segMerge ch9p28b172 ch9p28b173)))
end A5.Interval.Seven

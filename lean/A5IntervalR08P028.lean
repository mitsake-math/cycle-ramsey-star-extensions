import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p28b168:Segment (check step 7 lev7 lev8) 21504 21632:=segChecked (a:=21504) (c:=128) (by decide +kernel)
private theorem ch8p28b169:Segment (check step 7 lev7 lev8) 21632 21760:=segChecked (a:=21632) (c:=128) (by decide +kernel)
private theorem ch8p28b170:Segment (check step 7 lev7 lev8) 21760 21888:=segChecked (a:=21760) (c:=128) (by decide +kernel)
private theorem ch8p28b171:Segment (check step 7 lev7 lev8) 21888 22016:=segChecked (a:=21888) (c:=128) (by decide +kernel)
private theorem ch8p28b172:Segment (check step 7 lev7 lev8) 22016 22144:=segChecked (a:=22016) (c:=128) (by decide +kernel)
private theorem ch8p28b173:Segment (check step 7 lev7 lev8) 22144 22272:=segChecked (a:=22144) (c:=128) (by decide +kernel)
theorem ch8p28:Segment (check step 7 lev7 lev8) 21504 22272:=(segMerge (segMerge ch8p28b168 (segMerge ch8p28b169 ch8p28b170)) (segMerge ch8p28b171 (segMerge ch8p28b172 ch8p28b173)))
end A5.Interval.Seven

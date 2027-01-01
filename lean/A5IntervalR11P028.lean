import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p28b168:Segment (check step 10 lev10 lev11) 21504 21632:=segChecked (a:=21504) (c:=128) (by decide +kernel)
private theorem ch11p28b169:Segment (check step 10 lev10 lev11) 21632 21760:=segChecked (a:=21632) (c:=128) (by decide +kernel)
private theorem ch11p28b170:Segment (check step 10 lev10 lev11) 21760 21888:=segChecked (a:=21760) (c:=128) (by decide +kernel)
private theorem ch11p28b171:Segment (check step 10 lev10 lev11) 21888 22016:=segChecked (a:=21888) (c:=128) (by decide +kernel)
private theorem ch11p28b172:Segment (check step 10 lev10 lev11) 22016 22144:=segChecked (a:=22016) (c:=128) (by decide +kernel)
private theorem ch11p28b173:Segment (check step 10 lev10 lev11) 22144 22272:=segChecked (a:=22144) (c:=128) (by decide +kernel)
theorem ch11p28:Segment (check step 10 lev10 lev11) 21504 22272:=(segMerge (segMerge ch11p28b168 (segMerge ch11p28b169 ch11p28b170)) (segMerge ch11p28b171 (segMerge ch11p28b172 ch11p28b173)))
end A5.Interval.Seven

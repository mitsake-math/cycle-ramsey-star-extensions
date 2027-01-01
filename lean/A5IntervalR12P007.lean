import A5IntervalData11
import A5IntervalData12
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch12p7b42:Segment (check step 11 lev11 lev12) 5376 5504:=segChecked (a:=5376) (c:=128) (by decide +kernel)
private theorem ch12p7b43:Segment (check step 11 lev11 lev12) 5504 5632:=segChecked (a:=5504) (c:=128) (by decide +kernel)
private theorem ch12p7b44:Segment (check step 11 lev11 lev12) 5632 5760:=segChecked (a:=5632) (c:=128) (by decide +kernel)
private theorem ch12p7b45:Segment (check step 11 lev11 lev12) 5760 5888:=segChecked (a:=5760) (c:=128) (by decide +kernel)
private theorem ch12p7b46:Segment (check step 11 lev11 lev12) 5888 6016:=segChecked (a:=5888) (c:=128) (by decide +kernel)
private theorem ch12p7b47:Segment (check step 11 lev11 lev12) 6016 6144:=segChecked (a:=6016) (c:=128) (by decide +kernel)
theorem ch12p7:Segment (check step 11 lev11 lev12) 5376 6144:=(segMerge (segMerge ch12p7b42 (segMerge ch12p7b43 ch12p7b44)) (segMerge ch12p7b45 (segMerge ch12p7b46 ch12p7b47)))
end A5.Interval.Seven

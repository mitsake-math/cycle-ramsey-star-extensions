import A5IntervalData11
import A5IntervalData12
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch12p4b24:Segment (check step 11 lev11 lev12) 3072 3200:=segChecked (a:=3072) (c:=128) (by decide +kernel)
private theorem ch12p4b25:Segment (check step 11 lev11 lev12) 3200 3328:=segChecked (a:=3200) (c:=128) (by decide +kernel)
private theorem ch12p4b26:Segment (check step 11 lev11 lev12) 3328 3456:=segChecked (a:=3328) (c:=128) (by decide +kernel)
private theorem ch12p4b27:Segment (check step 11 lev11 lev12) 3456 3584:=segChecked (a:=3456) (c:=128) (by decide +kernel)
private theorem ch12p4b28:Segment (check step 11 lev11 lev12) 3584 3712:=segChecked (a:=3584) (c:=128) (by decide +kernel)
private theorem ch12p4b29:Segment (check step 11 lev11 lev12) 3712 3840:=segChecked (a:=3712) (c:=128) (by decide +kernel)
theorem ch12p4:Segment (check step 11 lev11 lev12) 3072 3840:=(segMerge (segMerge ch12p4b24 (segMerge ch12p4b25 ch12p4b26)) (segMerge ch12p4b27 (segMerge ch12p4b28 ch12p4b29)))
end A5.Interval.Seven

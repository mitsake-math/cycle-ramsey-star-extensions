import A5IntervalData03
import A5IntervalData04
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch4p4b24:Segment (check step 3 lev3 lev4) 3072 3200:=segChecked (a:=3072) (c:=128) (by decide +kernel)
private theorem ch4p4b25:Segment (check step 3 lev3 lev4) 3200 3328:=segChecked (a:=3200) (c:=128) (by decide +kernel)
private theorem ch4p4b26:Segment (check step 3 lev3 lev4) 3328 3456:=segChecked (a:=3328) (c:=128) (by decide +kernel)
private theorem ch4p4b27:Segment (check step 3 lev3 lev4) 3456 3584:=segChecked (a:=3456) (c:=128) (by decide +kernel)
private theorem ch4p4b28:Segment (check step 3 lev3 lev4) 3584 3596:=segChecked (a:=3584) (c:=12) (by decide +kernel)
theorem ch4p4:Segment (check step 3 lev3 lev4) 3072 3596:=(segMerge (segMerge ch4p4b24 ch4p4b25) (segMerge ch4p4b26 (segMerge ch4p4b27 ch4p4b28)))
end A5.Interval.Seven

import A5IntervalData11
import A5IntervalData12
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch12p17b102:Segment (check step 11 lev11 lev12) 13056 13184:=segChecked (a:=13056) (c:=128) (by decide +kernel)
private theorem ch12p17b103:Segment (check step 11 lev11 lev12) 13184 13312:=segChecked (a:=13184) (c:=128) (by decide +kernel)
private theorem ch12p17b104:Segment (check step 11 lev11 lev12) 13312 13440:=segChecked (a:=13312) (c:=128) (by decide +kernel)
private theorem ch12p17b105:Segment (check step 11 lev11 lev12) 13440 13568:=segChecked (a:=13440) (c:=128) (by decide +kernel)
private theorem ch12p17b106:Segment (check step 11 lev11 lev12) 13568 13696:=segChecked (a:=13568) (c:=128) (by decide +kernel)
private theorem ch12p17b107:Segment (check step 11 lev11 lev12) 13696 13824:=segChecked (a:=13696) (c:=128) (by decide +kernel)
theorem ch12p17:Segment (check step 11 lev11 lev12) 13056 13824:=(segMerge (segMerge ch12p17b102 (segMerge ch12p17b103 ch12p17b104)) (segMerge ch12p17b105 (segMerge ch12p17b106 ch12p17b107)))
end A5.Interval.Seven

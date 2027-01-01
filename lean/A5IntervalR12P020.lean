import A5IntervalData11
import A5IntervalData12
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch12p20b120:Segment (check step 11 lev11 lev12) 15360 15488:=segChecked (a:=15360) (c:=128) (by decide +kernel)
private theorem ch12p20b121:Segment (check step 11 lev11 lev12) 15488 15616:=segChecked (a:=15488) (c:=128) (by decide +kernel)
private theorem ch12p20b122:Segment (check step 11 lev11 lev12) 15616 15744:=segChecked (a:=15616) (c:=128) (by decide +kernel)
private theorem ch12p20b123:Segment (check step 11 lev11 lev12) 15744 15872:=segChecked (a:=15744) (c:=128) (by decide +kernel)
private theorem ch12p20b124:Segment (check step 11 lev11 lev12) 15872 16000:=segChecked (a:=15872) (c:=128) (by decide +kernel)
private theorem ch12p20b125:Segment (check step 11 lev11 lev12) 16000 16128:=segChecked (a:=16000) (c:=128) (by decide +kernel)
theorem ch12p20:Segment (check step 11 lev11 lev12) 15360 16128:=(segMerge (segMerge ch12p20b120 (segMerge ch12p20b121 ch12p20b122)) (segMerge ch12p20b123 (segMerge ch12p20b124 ch12p20b125)))
end A5.Interval.Seven

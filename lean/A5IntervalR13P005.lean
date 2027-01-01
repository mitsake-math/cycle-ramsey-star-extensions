import A5IntervalData12
import A5IntervalData13
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch13p5b30:Segment (check step 12 lev12 lev13) 3840 3968:=segChecked (a:=3840) (c:=128) (by decide +kernel)
private theorem ch13p5b31:Segment (check step 12 lev12 lev13) 3968 4096:=segChecked (a:=3968) (c:=128) (by decide +kernel)
private theorem ch13p5b32:Segment (check step 12 lev12 lev13) 4096 4224:=segChecked (a:=4096) (c:=128) (by decide +kernel)
private theorem ch13p5b33:Segment (check step 12 lev12 lev13) 4224 4352:=segChecked (a:=4224) (c:=128) (by decide +kernel)
private theorem ch13p5b34:Segment (check step 12 lev12 lev13) 4352 4480:=segChecked (a:=4352) (c:=128) (by decide +kernel)
private theorem ch13p5b35:Segment (check step 12 lev12 lev13) 4480 4608:=segChecked (a:=4480) (c:=128) (by decide +kernel)
theorem ch13p5:Segment (check step 12 lev12 lev13) 3840 4608:=(segMerge (segMerge ch13p5b30 (segMerge ch13p5b31 ch13p5b32)) (segMerge ch13p5b33 (segMerge ch13p5b34 ch13p5b35)))
end A5.Interval.Seven

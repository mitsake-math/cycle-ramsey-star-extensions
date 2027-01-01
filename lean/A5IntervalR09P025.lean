import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p25b150:Segment (check step 8 lev8 lev9) 19200 19328:=segChecked (a:=19200) (c:=128) (by decide +kernel)
private theorem ch9p25b151:Segment (check step 8 lev8 lev9) 19328 19456:=segChecked (a:=19328) (c:=128) (by decide +kernel)
private theorem ch9p25b152:Segment (check step 8 lev8 lev9) 19456 19584:=segChecked (a:=19456) (c:=128) (by decide +kernel)
private theorem ch9p25b153:Segment (check step 8 lev8 lev9) 19584 19712:=segChecked (a:=19584) (c:=128) (by decide +kernel)
private theorem ch9p25b154:Segment (check step 8 lev8 lev9) 19712 19840:=segChecked (a:=19712) (c:=128) (by decide +kernel)
private theorem ch9p25b155:Segment (check step 8 lev8 lev9) 19840 19968:=segChecked (a:=19840) (c:=128) (by decide +kernel)
theorem ch9p25:Segment (check step 8 lev8 lev9) 19200 19968:=(segMerge (segMerge ch9p25b150 (segMerge ch9p25b151 ch9p25b152)) (segMerge ch9p25b153 (segMerge ch9p25b154 ch9p25b155)))
end A5.Interval.Seven

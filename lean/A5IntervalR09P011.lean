import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p11b66:Segment (check step 8 lev8 lev9) 8448 8576:=segChecked (a:=8448) (c:=128) (by decide +kernel)
private theorem ch9p11b67:Segment (check step 8 lev8 lev9) 8576 8704:=segChecked (a:=8576) (c:=128) (by decide +kernel)
private theorem ch9p11b68:Segment (check step 8 lev8 lev9) 8704 8832:=segChecked (a:=8704) (c:=128) (by decide +kernel)
private theorem ch9p11b69:Segment (check step 8 lev8 lev9) 8832 8960:=segChecked (a:=8832) (c:=128) (by decide +kernel)
private theorem ch9p11b70:Segment (check step 8 lev8 lev9) 8960 9088:=segChecked (a:=8960) (c:=128) (by decide +kernel)
private theorem ch9p11b71:Segment (check step 8 lev8 lev9) 9088 9216:=segChecked (a:=9088) (c:=128) (by decide +kernel)
theorem ch9p11:Segment (check step 8 lev8 lev9) 8448 9216:=(segMerge (segMerge ch9p11b66 (segMerge ch9p11b67 ch9p11b68)) (segMerge ch9p11b69 (segMerge ch9p11b70 ch9p11b71)))
end A5.Interval.Seven

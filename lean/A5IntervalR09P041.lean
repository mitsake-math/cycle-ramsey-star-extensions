import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p41b246:Segment (check step 8 lev8 lev9) 31488 31616:=segChecked (a:=31488) (c:=128) (by decide +kernel)
private theorem ch9p41b247:Segment (check step 8 lev8 lev9) 31616 31744:=segChecked (a:=31616) (c:=128) (by decide +kernel)
private theorem ch9p41b248:Segment (check step 8 lev8 lev9) 31744 31872:=segChecked (a:=31744) (c:=128) (by decide +kernel)
private theorem ch9p41b249:Segment (check step 8 lev8 lev9) 31872 32000:=segChecked (a:=31872) (c:=128) (by decide +kernel)
private theorem ch9p41b250:Segment (check step 8 lev8 lev9) 32000 32128:=segChecked (a:=32000) (c:=128) (by decide +kernel)
private theorem ch9p41b251:Segment (check step 8 lev8 lev9) 32128 32256:=segChecked (a:=32128) (c:=128) (by decide +kernel)
theorem ch9p41:Segment (check step 8 lev8 lev9) 31488 32256:=(segMerge (segMerge ch9p41b246 (segMerge ch9p41b247 ch9p41b248)) (segMerge ch9p41b249 (segMerge ch9p41b250 ch9p41b251)))
end A5.Interval.Seven

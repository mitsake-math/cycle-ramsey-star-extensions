import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p41b246:Segment (check step 9 lev9 lev10) 31488 31616:=segChecked (a:=31488) (c:=128) (by decide +kernel)
private theorem ch10p41b247:Segment (check step 9 lev9 lev10) 31616 31744:=segChecked (a:=31616) (c:=128) (by decide +kernel)
private theorem ch10p41b248:Segment (check step 9 lev9 lev10) 31744 31872:=segChecked (a:=31744) (c:=128) (by decide +kernel)
private theorem ch10p41b249:Segment (check step 9 lev9 lev10) 31872 32000:=segChecked (a:=31872) (c:=128) (by decide +kernel)
private theorem ch10p41b250:Segment (check step 9 lev9 lev10) 32000 32128:=segChecked (a:=32000) (c:=128) (by decide +kernel)
private theorem ch10p41b251:Segment (check step 9 lev9 lev10) 32128 32256:=segChecked (a:=32128) (c:=128) (by decide +kernel)
theorem ch10p41:Segment (check step 9 lev9 lev10) 31488 32256:=(segMerge (segMerge ch10p41b246 (segMerge ch10p41b247 ch10p41b248)) (segMerge ch10p41b249 (segMerge ch10p41b250 ch10p41b251)))
end A5.Interval.Seven

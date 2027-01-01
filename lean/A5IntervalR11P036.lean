import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p36b216:Segment (check step 10 lev10 lev11) 27648 27776:=segChecked (a:=27648) (c:=128) (by decide +kernel)
private theorem ch11p36b217:Segment (check step 10 lev10 lev11) 27776 27904:=segChecked (a:=27776) (c:=128) (by decide +kernel)
private theorem ch11p36b218:Segment (check step 10 lev10 lev11) 27904 28032:=segChecked (a:=27904) (c:=128) (by decide +kernel)
private theorem ch11p36b219:Segment (check step 10 lev10 lev11) 28032 28160:=segChecked (a:=28032) (c:=128) (by decide +kernel)
private theorem ch11p36b220:Segment (check step 10 lev10 lev11) 28160 28288:=segChecked (a:=28160) (c:=128) (by decide +kernel)
private theorem ch11p36b221:Segment (check step 10 lev10 lev11) 28288 28416:=segChecked (a:=28288) (c:=128) (by decide +kernel)
theorem ch11p36:Segment (check step 10 lev10 lev11) 27648 28416:=(segMerge (segMerge ch11p36b216 (segMerge ch11p36b217 ch11p36b218)) (segMerge ch11p36b219 (segMerge ch11p36b220 ch11p36b221)))
end A5.Interval.Seven

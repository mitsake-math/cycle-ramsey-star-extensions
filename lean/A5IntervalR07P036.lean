import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p36b216:Segment (check step 6 lev6 lev7) 27648 27776:=segChecked (a:=27648) (c:=128) (by decide +kernel)
private theorem ch7p36b217:Segment (check step 6 lev6 lev7) 27776 27904:=segChecked (a:=27776) (c:=128) (by decide +kernel)
private theorem ch7p36b218:Segment (check step 6 lev6 lev7) 27904 28032:=segChecked (a:=27904) (c:=128) (by decide +kernel)
private theorem ch7p36b219:Segment (check step 6 lev6 lev7) 28032 28160:=segChecked (a:=28032) (c:=128) (by decide +kernel)
private theorem ch7p36b220:Segment (check step 6 lev6 lev7) 28160 28288:=segChecked (a:=28160) (c:=128) (by decide +kernel)
private theorem ch7p36b221:Segment (check step 6 lev6 lev7) 28288 28416:=segChecked (a:=28288) (c:=128) (by decide +kernel)
theorem ch7p36:Segment (check step 6 lev6 lev7) 27648 28416:=(segMerge (segMerge ch7p36b216 (segMerge ch7p36b217 ch7p36b218)) (segMerge ch7p36b219 (segMerge ch7p36b220 ch7p36b221)))
end A5.Interval.Seven

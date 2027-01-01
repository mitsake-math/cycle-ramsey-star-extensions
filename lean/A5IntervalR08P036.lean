import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p36b216:Segment (check step 7 lev7 lev8) 27648 27776:=segChecked (a:=27648) (c:=128) (by decide +kernel)
private theorem ch8p36b217:Segment (check step 7 lev7 lev8) 27776 27904:=segChecked (a:=27776) (c:=128) (by decide +kernel)
private theorem ch8p36b218:Segment (check step 7 lev7 lev8) 27904 28032:=segChecked (a:=27904) (c:=128) (by decide +kernel)
private theorem ch8p36b219:Segment (check step 7 lev7 lev8) 28032 28160:=segChecked (a:=28032) (c:=128) (by decide +kernel)
private theorem ch8p36b220:Segment (check step 7 lev7 lev8) 28160 28288:=segChecked (a:=28160) (c:=128) (by decide +kernel)
private theorem ch8p36b221:Segment (check step 7 lev7 lev8) 28288 28416:=segChecked (a:=28288) (c:=128) (by decide +kernel)
theorem ch8p36:Segment (check step 7 lev7 lev8) 27648 28416:=(segMerge (segMerge ch8p36b216 (segMerge ch8p36b217 ch8p36b218)) (segMerge ch8p36b219 (segMerge ch8p36b220 ch8p36b221)))
end A5.Interval.Seven

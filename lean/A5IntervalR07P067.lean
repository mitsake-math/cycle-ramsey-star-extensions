import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p67b402:Segment (check step 6 lev6 lev7) 51456 51584:=segChecked (a:=51456) (c:=128) (by decide +kernel)
private theorem ch7p67b403:Segment (check step 6 lev6 lev7) 51584 51712:=segChecked (a:=51584) (c:=128) (by decide +kernel)
private theorem ch7p67b404:Segment (check step 6 lev6 lev7) 51712 51840:=segChecked (a:=51712) (c:=128) (by decide +kernel)
private theorem ch7p67b405:Segment (check step 6 lev6 lev7) 51840 51968:=segChecked (a:=51840) (c:=128) (by decide +kernel)
private theorem ch7p67b406:Segment (check step 6 lev6 lev7) 51968 52096:=segChecked (a:=51968) (c:=128) (by decide +kernel)
private theorem ch7p67b407:Segment (check step 6 lev6 lev7) 52096 52224:=segChecked (a:=52096) (c:=128) (by decide +kernel)
theorem ch7p67:Segment (check step 6 lev6 lev7) 51456 52224:=(segMerge (segMerge ch7p67b402 (segMerge ch7p67b403 ch7p67b404)) (segMerge ch7p67b405 (segMerge ch7p67b406 ch7p67b407)))
end A5.Interval.Seven

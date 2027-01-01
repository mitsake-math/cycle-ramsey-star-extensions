import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p24b144:Segment (check step 8 lev8 lev9) 18432 18560:=segChecked (a:=18432) (c:=128) (by decide +kernel)
private theorem ch9p24b145:Segment (check step 8 lev8 lev9) 18560 18688:=segChecked (a:=18560) (c:=128) (by decide +kernel)
private theorem ch9p24b146:Segment (check step 8 lev8 lev9) 18688 18816:=segChecked (a:=18688) (c:=128) (by decide +kernel)
private theorem ch9p24b147:Segment (check step 8 lev8 lev9) 18816 18944:=segChecked (a:=18816) (c:=128) (by decide +kernel)
private theorem ch9p24b148:Segment (check step 8 lev8 lev9) 18944 19072:=segChecked (a:=18944) (c:=128) (by decide +kernel)
private theorem ch9p24b149:Segment (check step 8 lev8 lev9) 19072 19200:=segChecked (a:=19072) (c:=128) (by decide +kernel)
theorem ch9p24:Segment (check step 8 lev8 lev9) 18432 19200:=(segMerge (segMerge ch9p24b144 (segMerge ch9p24b145 ch9p24b146)) (segMerge ch9p24b147 (segMerge ch9p24b148 ch9p24b149)))
end A5.Interval.Seven

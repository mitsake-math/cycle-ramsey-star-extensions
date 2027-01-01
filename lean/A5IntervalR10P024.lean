import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p24b144:Segment (check step 9 lev9 lev10) 18432 18560:=segChecked (a:=18432) (c:=128) (by decide +kernel)
private theorem ch10p24b145:Segment (check step 9 lev9 lev10) 18560 18688:=segChecked (a:=18560) (c:=128) (by decide +kernel)
private theorem ch10p24b146:Segment (check step 9 lev9 lev10) 18688 18816:=segChecked (a:=18688) (c:=128) (by decide +kernel)
private theorem ch10p24b147:Segment (check step 9 lev9 lev10) 18816 18944:=segChecked (a:=18816) (c:=128) (by decide +kernel)
private theorem ch10p24b148:Segment (check step 9 lev9 lev10) 18944 19072:=segChecked (a:=18944) (c:=128) (by decide +kernel)
private theorem ch10p24b149:Segment (check step 9 lev9 lev10) 19072 19200:=segChecked (a:=19072) (c:=128) (by decide +kernel)
theorem ch10p24:Segment (check step 9 lev9 lev10) 18432 19200:=(segMerge (segMerge ch10p24b144 (segMerge ch10p24b145 ch10p24b146)) (segMerge ch10p24b147 (segMerge ch10p24b148 ch10p24b149)))
end A5.Interval.Seven

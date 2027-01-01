import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p24b144:Segment (check step 10 lev10 lev11) 18432 18560:=segChecked (a:=18432) (c:=128) (by decide +kernel)
private theorem ch11p24b145:Segment (check step 10 lev10 lev11) 18560 18688:=segChecked (a:=18560) (c:=128) (by decide +kernel)
private theorem ch11p24b146:Segment (check step 10 lev10 lev11) 18688 18816:=segChecked (a:=18688) (c:=128) (by decide +kernel)
private theorem ch11p24b147:Segment (check step 10 lev10 lev11) 18816 18944:=segChecked (a:=18816) (c:=128) (by decide +kernel)
private theorem ch11p24b148:Segment (check step 10 lev10 lev11) 18944 19072:=segChecked (a:=18944) (c:=128) (by decide +kernel)
private theorem ch11p24b149:Segment (check step 10 lev10 lev11) 19072 19200:=segChecked (a:=19072) (c:=128) (by decide +kernel)
theorem ch11p24:Segment (check step 10 lev10 lev11) 18432 19200:=(segMerge (segMerge ch11p24b144 (segMerge ch11p24b145 ch11p24b146)) (segMerge ch11p24b147 (segMerge ch11p24b148 ch11p24b149)))
end A5.Interval.Seven

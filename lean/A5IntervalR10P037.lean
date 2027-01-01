import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p37b222:Segment (check step 9 lev9 lev10) 28416 28544:=segChecked (a:=28416) (c:=128) (by decide +kernel)
private theorem ch10p37b223:Segment (check step 9 lev9 lev10) 28544 28672:=segChecked (a:=28544) (c:=128) (by decide +kernel)
private theorem ch10p37b224:Segment (check step 9 lev9 lev10) 28672 28800:=segChecked (a:=28672) (c:=128) (by decide +kernel)
private theorem ch10p37b225:Segment (check step 9 lev9 lev10) 28800 28928:=segChecked (a:=28800) (c:=128) (by decide +kernel)
private theorem ch10p37b226:Segment (check step 9 lev9 lev10) 28928 29056:=segChecked (a:=28928) (c:=128) (by decide +kernel)
private theorem ch10p37b227:Segment (check step 9 lev9 lev10) 29056 29184:=segChecked (a:=29056) (c:=128) (by decide +kernel)
theorem ch10p37:Segment (check step 9 lev9 lev10) 28416 29184:=(segMerge (segMerge ch10p37b222 (segMerge ch10p37b223 ch10p37b224)) (segMerge ch10p37b225 (segMerge ch10p37b226 ch10p37b227)))
end A5.Interval.Seven

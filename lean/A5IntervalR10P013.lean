import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p13b78:Segment (check step 9 lev9 lev10) 9984 10112:=segChecked (a:=9984) (c:=128) (by decide +kernel)
private theorem ch10p13b79:Segment (check step 9 lev9 lev10) 10112 10240:=segChecked (a:=10112) (c:=128) (by decide +kernel)
private theorem ch10p13b80:Segment (check step 9 lev9 lev10) 10240 10368:=segChecked (a:=10240) (c:=128) (by decide +kernel)
private theorem ch10p13b81:Segment (check step 9 lev9 lev10) 10368 10496:=segChecked (a:=10368) (c:=128) (by decide +kernel)
private theorem ch10p13b82:Segment (check step 9 lev9 lev10) 10496 10624:=segChecked (a:=10496) (c:=128) (by decide +kernel)
private theorem ch10p13b83:Segment (check step 9 lev9 lev10) 10624 10752:=segChecked (a:=10624) (c:=128) (by decide +kernel)
theorem ch10p13:Segment (check step 9 lev9 lev10) 9984 10752:=(segMerge (segMerge ch10p13b78 (segMerge ch10p13b79 ch10p13b80)) (segMerge ch10p13b81 (segMerge ch10p13b82 ch10p13b83)))
end A5.Interval.Seven

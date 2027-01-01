import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p16b96:Segment (check step 9 lev9 lev10) 12288 12416:=segChecked (a:=12288) (c:=128) (by decide +kernel)
private theorem ch10p16b97:Segment (check step 9 lev9 lev10) 12416 12544:=segChecked (a:=12416) (c:=128) (by decide +kernel)
private theorem ch10p16b98:Segment (check step 9 lev9 lev10) 12544 12672:=segChecked (a:=12544) (c:=128) (by decide +kernel)
private theorem ch10p16b99:Segment (check step 9 lev9 lev10) 12672 12800:=segChecked (a:=12672) (c:=128) (by decide +kernel)
private theorem ch10p16b100:Segment (check step 9 lev9 lev10) 12800 12928:=segChecked (a:=12800) (c:=128) (by decide +kernel)
private theorem ch10p16b101:Segment (check step 9 lev9 lev10) 12928 13056:=segChecked (a:=12928) (c:=128) (by decide +kernel)
theorem ch10p16:Segment (check step 9 lev9 lev10) 12288 13056:=(segMerge (segMerge ch10p16b96 (segMerge ch10p16b97 ch10p16b98)) (segMerge ch10p16b99 (segMerge ch10p16b100 ch10p16b101)))
end A5.Interval.Seven

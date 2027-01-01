import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p16b96:Segment (check step 6 lev6 lev7) 12288 12416:=segChecked (a:=12288) (c:=128) (by decide +kernel)
private theorem ch7p16b97:Segment (check step 6 lev6 lev7) 12416 12544:=segChecked (a:=12416) (c:=128) (by decide +kernel)
private theorem ch7p16b98:Segment (check step 6 lev6 lev7) 12544 12672:=segChecked (a:=12544) (c:=128) (by decide +kernel)
private theorem ch7p16b99:Segment (check step 6 lev6 lev7) 12672 12800:=segChecked (a:=12672) (c:=128) (by decide +kernel)
private theorem ch7p16b100:Segment (check step 6 lev6 lev7) 12800 12928:=segChecked (a:=12800) (c:=128) (by decide +kernel)
private theorem ch7p16b101:Segment (check step 6 lev6 lev7) 12928 13056:=segChecked (a:=12928) (c:=128) (by decide +kernel)
theorem ch7p16:Segment (check step 6 lev6 lev7) 12288 13056:=(segMerge (segMerge ch7p16b96 (segMerge ch7p16b97 ch7p16b98)) (segMerge ch7p16b99 (segMerge ch7p16b100 ch7p16b101)))
end A5.Interval.Seven

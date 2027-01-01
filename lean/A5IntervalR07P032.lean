import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p32b192:Segment (check step 6 lev6 lev7) 24576 24704:=segChecked (a:=24576) (c:=128) (by decide +kernel)
private theorem ch7p32b193:Segment (check step 6 lev6 lev7) 24704 24832:=segChecked (a:=24704) (c:=128) (by decide +kernel)
private theorem ch7p32b194:Segment (check step 6 lev6 lev7) 24832 24960:=segChecked (a:=24832) (c:=128) (by decide +kernel)
private theorem ch7p32b195:Segment (check step 6 lev6 lev7) 24960 25088:=segChecked (a:=24960) (c:=128) (by decide +kernel)
private theorem ch7p32b196:Segment (check step 6 lev6 lev7) 25088 25216:=segChecked (a:=25088) (c:=128) (by decide +kernel)
private theorem ch7p32b197:Segment (check step 6 lev6 lev7) 25216 25344:=segChecked (a:=25216) (c:=128) (by decide +kernel)
theorem ch7p32:Segment (check step 6 lev6 lev7) 24576 25344:=(segMerge (segMerge ch7p32b192 (segMerge ch7p32b193 ch7p32b194)) (segMerge ch7p32b195 (segMerge ch7p32b196 ch7p32b197)))
end A5.Interval.Seven

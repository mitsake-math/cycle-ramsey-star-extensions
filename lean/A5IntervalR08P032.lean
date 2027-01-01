import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p32b192:Segment (check step 7 lev7 lev8) 24576 24704:=segChecked (a:=24576) (c:=128) (by decide +kernel)
private theorem ch8p32b193:Segment (check step 7 lev7 lev8) 24704 24832:=segChecked (a:=24704) (c:=128) (by decide +kernel)
private theorem ch8p32b194:Segment (check step 7 lev7 lev8) 24832 24960:=segChecked (a:=24832) (c:=128) (by decide +kernel)
private theorem ch8p32b195:Segment (check step 7 lev7 lev8) 24960 25088:=segChecked (a:=24960) (c:=128) (by decide +kernel)
private theorem ch8p32b196:Segment (check step 7 lev7 lev8) 25088 25216:=segChecked (a:=25088) (c:=128) (by decide +kernel)
private theorem ch8p32b197:Segment (check step 7 lev7 lev8) 25216 25344:=segChecked (a:=25216) (c:=128) (by decide +kernel)
theorem ch8p32:Segment (check step 7 lev7 lev8) 24576 25344:=(segMerge (segMerge ch8p32b192 (segMerge ch8p32b193 ch8p32b194)) (segMerge ch8p32b195 (segMerge ch8p32b196 ch8p32b197)))
end A5.Interval.Seven

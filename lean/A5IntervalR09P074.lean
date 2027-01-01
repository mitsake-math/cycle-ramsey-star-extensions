import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p74b444:Segment (check step 8 lev8 lev9) 56832 56960:=segChecked (a:=56832) (c:=128) (by decide +kernel)
private theorem ch9p74b445:Segment (check step 8 lev8 lev9) 56960 57088:=segChecked (a:=56960) (c:=128) (by decide +kernel)
private theorem ch9p74b446:Segment (check step 8 lev8 lev9) 57088 57216:=segChecked (a:=57088) (c:=128) (by decide +kernel)
private theorem ch9p74b447:Segment (check step 8 lev8 lev9) 57216 57344:=segChecked (a:=57216) (c:=128) (by decide +kernel)
private theorem ch9p74b448:Segment (check step 8 lev8 lev9) 57344 57472:=segChecked (a:=57344) (c:=128) (by decide +kernel)
private theorem ch9p74b449:Segment (check step 8 lev8 lev9) 57472 57600:=segChecked (a:=57472) (c:=128) (by decide +kernel)
theorem ch9p74:Segment (check step 8 lev8 lev9) 56832 57600:=(segMerge (segMerge ch9p74b444 (segMerge ch9p74b445 ch9p74b446)) (segMerge ch9p74b447 (segMerge ch9p74b448 ch9p74b449)))
end A5.Interval.Seven

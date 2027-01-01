import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p89b534:Segment (check step 7 lev7 lev8) 68352 68480:=segChecked (a:=68352) (c:=128) (by decide +kernel)
private theorem ch8p89b535:Segment (check step 7 lev7 lev8) 68480 68608:=segChecked (a:=68480) (c:=128) (by decide +kernel)
private theorem ch8p89b536:Segment (check step 7 lev7 lev8) 68608 68736:=segChecked (a:=68608) (c:=128) (by decide +kernel)
private theorem ch8p89b537:Segment (check step 7 lev7 lev8) 68736 68864:=segChecked (a:=68736) (c:=128) (by decide +kernel)
private theorem ch8p89b538:Segment (check step 7 lev7 lev8) 68864 68992:=segChecked (a:=68864) (c:=128) (by decide +kernel)
private theorem ch8p89b539:Segment (check step 7 lev7 lev8) 68992 69120:=segChecked (a:=68992) (c:=128) (by decide +kernel)
theorem ch8p89:Segment (check step 7 lev7 lev8) 68352 69120:=(segMerge (segMerge ch8p89b534 (segMerge ch8p89b535 ch8p89b536)) (segMerge ch8p89b537 (segMerge ch8p89b538 ch8p89b539)))
end A5.Interval.Seven

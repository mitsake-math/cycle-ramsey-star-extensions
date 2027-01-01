import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p31b186:Segment (check step 6 lev6 lev7) 23808 23936:=segChecked (a:=23808) (c:=128) (by decide +kernel)
private theorem ch7p31b187:Segment (check step 6 lev6 lev7) 23936 24064:=segChecked (a:=23936) (c:=128) (by decide +kernel)
private theorem ch7p31b188:Segment (check step 6 lev6 lev7) 24064 24192:=segChecked (a:=24064) (c:=128) (by decide +kernel)
private theorem ch7p31b189:Segment (check step 6 lev6 lev7) 24192 24320:=segChecked (a:=24192) (c:=128) (by decide +kernel)
private theorem ch7p31b190:Segment (check step 6 lev6 lev7) 24320 24448:=segChecked (a:=24320) (c:=128) (by decide +kernel)
private theorem ch7p31b191:Segment (check step 6 lev6 lev7) 24448 24576:=segChecked (a:=24448) (c:=128) (by decide +kernel)
theorem ch7p31:Segment (check step 6 lev6 lev7) 23808 24576:=(segMerge (segMerge ch7p31b186 (segMerge ch7p31b187 ch7p31b188)) (segMerge ch7p31b189 (segMerge ch7p31b190 ch7p31b191)))
end A5.Interval.Seven

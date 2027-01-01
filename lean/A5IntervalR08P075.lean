import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p75b450:Segment (check step 7 lev7 lev8) 57600 57728:=segChecked (a:=57600) (c:=128) (by decide +kernel)
private theorem ch8p75b451:Segment (check step 7 lev7 lev8) 57728 57856:=segChecked (a:=57728) (c:=128) (by decide +kernel)
private theorem ch8p75b452:Segment (check step 7 lev7 lev8) 57856 57984:=segChecked (a:=57856) (c:=128) (by decide +kernel)
private theorem ch8p75b453:Segment (check step 7 lev7 lev8) 57984 58112:=segChecked (a:=57984) (c:=128) (by decide +kernel)
private theorem ch8p75b454:Segment (check step 7 lev7 lev8) 58112 58240:=segChecked (a:=58112) (c:=128) (by decide +kernel)
private theorem ch8p75b455:Segment (check step 7 lev7 lev8) 58240 58368:=segChecked (a:=58240) (c:=128) (by decide +kernel)
theorem ch8p75:Segment (check step 7 lev7 lev8) 57600 58368:=(segMerge (segMerge ch8p75b450 (segMerge ch8p75b451 ch8p75b452)) (segMerge ch8p75b453 (segMerge ch8p75b454 ch8p75b455)))
end A5.Interval.Seven

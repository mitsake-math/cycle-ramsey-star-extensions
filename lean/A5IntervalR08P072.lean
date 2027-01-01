import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p72b432:Segment (check step 7 lev7 lev8) 55296 55424:=segChecked (a:=55296) (c:=128) (by decide +kernel)
private theorem ch8p72b433:Segment (check step 7 lev7 lev8) 55424 55552:=segChecked (a:=55424) (c:=128) (by decide +kernel)
private theorem ch8p72b434:Segment (check step 7 lev7 lev8) 55552 55680:=segChecked (a:=55552) (c:=128) (by decide +kernel)
private theorem ch8p72b435:Segment (check step 7 lev7 lev8) 55680 55808:=segChecked (a:=55680) (c:=128) (by decide +kernel)
private theorem ch8p72b436:Segment (check step 7 lev7 lev8) 55808 55936:=segChecked (a:=55808) (c:=128) (by decide +kernel)
private theorem ch8p72b437:Segment (check step 7 lev7 lev8) 55936 56064:=segChecked (a:=55936) (c:=128) (by decide +kernel)
theorem ch8p72:Segment (check step 7 lev7 lev8) 55296 56064:=(segMerge (segMerge ch8p72b432 (segMerge ch8p72b433 ch8p72b434)) (segMerge ch8p72b435 (segMerge ch8p72b436 ch8p72b437)))
end A5.Interval.Seven

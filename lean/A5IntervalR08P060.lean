import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p60b360:Segment (check step 7 lev7 lev8) 46080 46208:=segChecked (a:=46080) (c:=128) (by decide +kernel)
private theorem ch8p60b361:Segment (check step 7 lev7 lev8) 46208 46336:=segChecked (a:=46208) (c:=128) (by decide +kernel)
private theorem ch8p60b362:Segment (check step 7 lev7 lev8) 46336 46464:=segChecked (a:=46336) (c:=128) (by decide +kernel)
private theorem ch8p60b363:Segment (check step 7 lev7 lev8) 46464 46592:=segChecked (a:=46464) (c:=128) (by decide +kernel)
private theorem ch8p60b364:Segment (check step 7 lev7 lev8) 46592 46720:=segChecked (a:=46592) (c:=128) (by decide +kernel)
private theorem ch8p60b365:Segment (check step 7 lev7 lev8) 46720 46848:=segChecked (a:=46720) (c:=128) (by decide +kernel)
theorem ch8p60:Segment (check step 7 lev7 lev8) 46080 46848:=(segMerge (segMerge ch8p60b360 (segMerge ch8p60b361 ch8p60b362)) (segMerge ch8p60b363 (segMerge ch8p60b364 ch8p60b365)))
end A5.Interval.Seven

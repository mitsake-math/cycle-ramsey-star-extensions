import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p60b360:Segment (check step 8 lev8 lev9) 46080 46208:=segChecked (a:=46080) (c:=128) (by decide +kernel)
private theorem ch9p60b361:Segment (check step 8 lev8 lev9) 46208 46336:=segChecked (a:=46208) (c:=128) (by decide +kernel)
private theorem ch9p60b362:Segment (check step 8 lev8 lev9) 46336 46464:=segChecked (a:=46336) (c:=128) (by decide +kernel)
private theorem ch9p60b363:Segment (check step 8 lev8 lev9) 46464 46592:=segChecked (a:=46464) (c:=128) (by decide +kernel)
private theorem ch9p60b364:Segment (check step 8 lev8 lev9) 46592 46720:=segChecked (a:=46592) (c:=128) (by decide +kernel)
private theorem ch9p60b365:Segment (check step 8 lev8 lev9) 46720 46848:=segChecked (a:=46720) (c:=128) (by decide +kernel)
theorem ch9p60:Segment (check step 8 lev8 lev9) 46080 46848:=(segMerge (segMerge ch9p60b360 (segMerge ch9p60b361 ch9p60b362)) (segMerge ch9p60b363 (segMerge ch9p60b364 ch9p60b365)))
end A5.Interval.Seven

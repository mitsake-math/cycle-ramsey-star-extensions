import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p60b360:Segment (check step 10 lev10 lev11) 46080 46208:=segChecked (a:=46080) (c:=128) (by decide +kernel)
private theorem ch11p60b361:Segment (check step 10 lev10 lev11) 46208 46336:=segChecked (a:=46208) (c:=128) (by decide +kernel)
private theorem ch11p60b362:Segment (check step 10 lev10 lev11) 46336 46464:=segChecked (a:=46336) (c:=128) (by decide +kernel)
private theorem ch11p60b363:Segment (check step 10 lev10 lev11) 46464 46592:=segChecked (a:=46464) (c:=128) (by decide +kernel)
private theorem ch11p60b364:Segment (check step 10 lev10 lev11) 46592 46720:=segChecked (a:=46592) (c:=128) (by decide +kernel)
private theorem ch11p60b365:Segment (check step 10 lev10 lev11) 46720 46848:=segChecked (a:=46720) (c:=128) (by decide +kernel)
theorem ch11p60:Segment (check step 10 lev10 lev11) 46080 46848:=(segMerge (segMerge ch11p60b360 (segMerge ch11p60b361 ch11p60b362)) (segMerge ch11p60b363 (segMerge ch11p60b364 ch11p60b365)))
end A5.Interval.Seven

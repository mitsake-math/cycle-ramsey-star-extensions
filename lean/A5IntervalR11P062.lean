import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p62b372:Segment (check step 10 lev10 lev11) 47616 47744:=segChecked (a:=47616) (c:=128) (by decide +kernel)
private theorem ch11p62b373:Segment (check step 10 lev10 lev11) 47744 47872:=segChecked (a:=47744) (c:=128) (by decide +kernel)
private theorem ch11p62b374:Segment (check step 10 lev10 lev11) 47872 48000:=segChecked (a:=47872) (c:=128) (by decide +kernel)
private theorem ch11p62b375:Segment (check step 10 lev10 lev11) 48000 48128:=segChecked (a:=48000) (c:=128) (by decide +kernel)
private theorem ch11p62b376:Segment (check step 10 lev10 lev11) 48128 48256:=segChecked (a:=48128) (c:=128) (by decide +kernel)
private theorem ch11p62b377:Segment (check step 10 lev10 lev11) 48256 48384:=segChecked (a:=48256) (c:=128) (by decide +kernel)
theorem ch11p62:Segment (check step 10 lev10 lev11) 47616 48384:=(segMerge (segMerge ch11p62b372 (segMerge ch11p62b373 ch11p62b374)) (segMerge ch11p62b375 (segMerge ch11p62b376 ch11p62b377)))
end A5.Interval.Seven

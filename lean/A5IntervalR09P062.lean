import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p62b372:Segment (check step 8 lev8 lev9) 47616 47744:=segChecked (a:=47616) (c:=128) (by decide +kernel)
private theorem ch9p62b373:Segment (check step 8 lev8 lev9) 47744 47872:=segChecked (a:=47744) (c:=128) (by decide +kernel)
private theorem ch9p62b374:Segment (check step 8 lev8 lev9) 47872 48000:=segChecked (a:=47872) (c:=128) (by decide +kernel)
private theorem ch9p62b375:Segment (check step 8 lev8 lev9) 48000 48128:=segChecked (a:=48000) (c:=128) (by decide +kernel)
private theorem ch9p62b376:Segment (check step 8 lev8 lev9) 48128 48256:=segChecked (a:=48128) (c:=128) (by decide +kernel)
private theorem ch9p62b377:Segment (check step 8 lev8 lev9) 48256 48384:=segChecked (a:=48256) (c:=128) (by decide +kernel)
theorem ch9p62:Segment (check step 8 lev8 lev9) 47616 48384:=(segMerge (segMerge ch9p62b372 (segMerge ch9p62b373 ch9p62b374)) (segMerge ch9p62b375 (segMerge ch9p62b376 ch9p62b377)))
end A5.Interval.Seven

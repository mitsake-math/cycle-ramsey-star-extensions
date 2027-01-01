import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p62b372:Segment (check step 7 lev7 lev8) 47616 47744:=segChecked (a:=47616) (c:=128) (by decide +kernel)
private theorem ch8p62b373:Segment (check step 7 lev7 lev8) 47744 47872:=segChecked (a:=47744) (c:=128) (by decide +kernel)
private theorem ch8p62b374:Segment (check step 7 lev7 lev8) 47872 48000:=segChecked (a:=47872) (c:=128) (by decide +kernel)
private theorem ch8p62b375:Segment (check step 7 lev7 lev8) 48000 48128:=segChecked (a:=48000) (c:=128) (by decide +kernel)
private theorem ch8p62b376:Segment (check step 7 lev7 lev8) 48128 48256:=segChecked (a:=48128) (c:=128) (by decide +kernel)
private theorem ch8p62b377:Segment (check step 7 lev7 lev8) 48256 48384:=segChecked (a:=48256) (c:=128) (by decide +kernel)
theorem ch8p62:Segment (check step 7 lev7 lev8) 47616 48384:=(segMerge (segMerge ch8p62b372 (segMerge ch8p62b373 ch8p62b374)) (segMerge ch8p62b375 (segMerge ch8p62b376 ch8p62b377)))
end A5.Interval.Seven

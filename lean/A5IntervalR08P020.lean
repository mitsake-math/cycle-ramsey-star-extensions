import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p20b120:Segment (check step 7 lev7 lev8) 15360 15488:=segChecked (a:=15360) (c:=128) (by decide +kernel)
private theorem ch8p20b121:Segment (check step 7 lev7 lev8) 15488 15616:=segChecked (a:=15488) (c:=128) (by decide +kernel)
private theorem ch8p20b122:Segment (check step 7 lev7 lev8) 15616 15744:=segChecked (a:=15616) (c:=128) (by decide +kernel)
private theorem ch8p20b123:Segment (check step 7 lev7 lev8) 15744 15872:=segChecked (a:=15744) (c:=128) (by decide +kernel)
private theorem ch8p20b124:Segment (check step 7 lev7 lev8) 15872 16000:=segChecked (a:=15872) (c:=128) (by decide +kernel)
private theorem ch8p20b125:Segment (check step 7 lev7 lev8) 16000 16128:=segChecked (a:=16000) (c:=128) (by decide +kernel)
theorem ch8p20:Segment (check step 7 lev7 lev8) 15360 16128:=(segMerge (segMerge ch8p20b120 (segMerge ch8p20b121 ch8p20b122)) (segMerge ch8p20b123 (segMerge ch8p20b124 ch8p20b125)))
end A5.Interval.Seven

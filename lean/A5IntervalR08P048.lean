import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p48b288:Segment (check step 7 lev7 lev8) 36864 36992:=segChecked (a:=36864) (c:=128) (by decide +kernel)
private theorem ch8p48b289:Segment (check step 7 lev7 lev8) 36992 37120:=segChecked (a:=36992) (c:=128) (by decide +kernel)
private theorem ch8p48b290:Segment (check step 7 lev7 lev8) 37120 37248:=segChecked (a:=37120) (c:=128) (by decide +kernel)
private theorem ch8p48b291:Segment (check step 7 lev7 lev8) 37248 37376:=segChecked (a:=37248) (c:=128) (by decide +kernel)
private theorem ch8p48b292:Segment (check step 7 lev7 lev8) 37376 37504:=segChecked (a:=37376) (c:=128) (by decide +kernel)
private theorem ch8p48b293:Segment (check step 7 lev7 lev8) 37504 37632:=segChecked (a:=37504) (c:=128) (by decide +kernel)
theorem ch8p48:Segment (check step 7 lev7 lev8) 36864 37632:=(segMerge (segMerge ch8p48b288 (segMerge ch8p48b289 ch8p48b290)) (segMerge ch8p48b291 (segMerge ch8p48b292 ch8p48b293)))
end A5.Interval.Seven

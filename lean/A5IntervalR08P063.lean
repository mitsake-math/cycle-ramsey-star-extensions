import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p63b378:Segment (check step 7 lev7 lev8) 48384 48512:=segChecked (a:=48384) (c:=128) (by decide +kernel)
private theorem ch8p63b379:Segment (check step 7 lev7 lev8) 48512 48640:=segChecked (a:=48512) (c:=128) (by decide +kernel)
private theorem ch8p63b380:Segment (check step 7 lev7 lev8) 48640 48768:=segChecked (a:=48640) (c:=128) (by decide +kernel)
private theorem ch8p63b381:Segment (check step 7 lev7 lev8) 48768 48896:=segChecked (a:=48768) (c:=128) (by decide +kernel)
private theorem ch8p63b382:Segment (check step 7 lev7 lev8) 48896 49024:=segChecked (a:=48896) (c:=128) (by decide +kernel)
private theorem ch8p63b383:Segment (check step 7 lev7 lev8) 49024 49152:=segChecked (a:=49024) (c:=128) (by decide +kernel)
theorem ch8p63:Segment (check step 7 lev7 lev8) 48384 49152:=(segMerge (segMerge ch8p63b378 (segMerge ch8p63b379 ch8p63b380)) (segMerge ch8p63b381 (segMerge ch8p63b382 ch8p63b383)))
end A5.Interval.Seven

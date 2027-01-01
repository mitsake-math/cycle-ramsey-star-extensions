import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p63b378:Segment (check step 6 lev6 lev7) 48384 48512:=segChecked (a:=48384) (c:=128) (by decide +kernel)
private theorem ch7p63b379:Segment (check step 6 lev6 lev7) 48512 48640:=segChecked (a:=48512) (c:=128) (by decide +kernel)
private theorem ch7p63b380:Segment (check step 6 lev6 lev7) 48640 48768:=segChecked (a:=48640) (c:=128) (by decide +kernel)
private theorem ch7p63b381:Segment (check step 6 lev6 lev7) 48768 48896:=segChecked (a:=48768) (c:=128) (by decide +kernel)
private theorem ch7p63b382:Segment (check step 6 lev6 lev7) 48896 49024:=segChecked (a:=48896) (c:=128) (by decide +kernel)
private theorem ch7p63b383:Segment (check step 6 lev6 lev7) 49024 49152:=segChecked (a:=49024) (c:=128) (by decide +kernel)
theorem ch7p63:Segment (check step 6 lev6 lev7) 48384 49152:=(segMerge (segMerge ch7p63b378 (segMerge ch7p63b379 ch7p63b380)) (segMerge ch7p63b381 (segMerge ch7p63b382 ch7p63b383)))
end A5.Interval.Seven

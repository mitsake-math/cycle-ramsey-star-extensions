import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p63b378:Segment (check step 10 lev10 lev11) 48384 48512:=segChecked (a:=48384) (c:=128) (by decide +kernel)
private theorem ch11p63b379:Segment (check step 10 lev10 lev11) 48512 48640:=segChecked (a:=48512) (c:=128) (by decide +kernel)
private theorem ch11p63b380:Segment (check step 10 lev10 lev11) 48640 48768:=segChecked (a:=48640) (c:=128) (by decide +kernel)
private theorem ch11p63b381:Segment (check step 10 lev10 lev11) 48768 48896:=segChecked (a:=48768) (c:=128) (by decide +kernel)
private theorem ch11p63b382:Segment (check step 10 lev10 lev11) 48896 48927:=segChecked (a:=48896) (c:=31) (by decide +kernel)
theorem ch11p63:Segment (check step 10 lev10 lev11) 48384 48927:=(segMerge (segMerge ch11p63b378 ch11p63b379) (segMerge ch11p63b380 (segMerge ch11p63b381 ch11p63b382)))
end A5.Interval.Seven

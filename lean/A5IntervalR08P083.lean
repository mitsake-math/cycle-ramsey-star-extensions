import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p83b498:Segment (check step 7 lev7 lev8) 63744 63872:=segChecked (a:=63744) (c:=128) (by decide +kernel)
private theorem ch8p83b499:Segment (check step 7 lev7 lev8) 63872 64000:=segChecked (a:=63872) (c:=128) (by decide +kernel)
private theorem ch8p83b500:Segment (check step 7 lev7 lev8) 64000 64128:=segChecked (a:=64000) (c:=128) (by decide +kernel)
private theorem ch8p83b501:Segment (check step 7 lev7 lev8) 64128 64256:=segChecked (a:=64128) (c:=128) (by decide +kernel)
private theorem ch8p83b502:Segment (check step 7 lev7 lev8) 64256 64384:=segChecked (a:=64256) (c:=128) (by decide +kernel)
private theorem ch8p83b503:Segment (check step 7 lev7 lev8) 64384 64512:=segChecked (a:=64384) (c:=128) (by decide +kernel)
theorem ch8p83:Segment (check step 7 lev7 lev8) 63744 64512:=(segMerge (segMerge ch8p83b498 (segMerge ch8p83b499 ch8p83b500)) (segMerge ch8p83b501 (segMerge ch8p83b502 ch8p83b503)))
end A5.Interval.Seven

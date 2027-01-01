import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p21b126:Segment (check step 6 lev6 lev7) 16128 16256:=segChecked (a:=16128) (c:=128) (by decide +kernel)
private theorem ch7p21b127:Segment (check step 6 lev6 lev7) 16256 16384:=segChecked (a:=16256) (c:=128) (by decide +kernel)
private theorem ch7p21b128:Segment (check step 6 lev6 lev7) 16384 16512:=segChecked (a:=16384) (c:=128) (by decide +kernel)
private theorem ch7p21b129:Segment (check step 6 lev6 lev7) 16512 16640:=segChecked (a:=16512) (c:=128) (by decide +kernel)
private theorem ch7p21b130:Segment (check step 6 lev6 lev7) 16640 16768:=segChecked (a:=16640) (c:=128) (by decide +kernel)
private theorem ch7p21b131:Segment (check step 6 lev6 lev7) 16768 16896:=segChecked (a:=16768) (c:=128) (by decide +kernel)
theorem ch7p21:Segment (check step 6 lev6 lev7) 16128 16896:=(segMerge (segMerge ch7p21b126 (segMerge ch7p21b127 ch7p21b128)) (segMerge ch7p21b129 (segMerge ch7p21b130 ch7p21b131)))
end A5.Interval.Seven

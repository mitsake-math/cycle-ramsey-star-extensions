import A5TruthData04
import A5TruthData05
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt5_384:Segment (truthCheck step 4 truth4 truth5) 384 400:=segChecked (a:=384) (c:=16) (by decide +kernel)
private theorem bt5_400:Segment (truthCheck step 4 truth4 truth5) 400 401:=segChecked (a:=400) (c:=1) (by decide +kernel)
theorem br5_384:Segment (truthCheck step 4 truth4 truth5) 384 401:=(segMerge bt5_384 bt5_400)
end A5.Interval.Seven

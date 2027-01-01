import A5TruthData02
import A5TruthData03
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt3_0:Segment (truthCheck step 2 truth2 truth3) 0 16:=segChecked (a:=0) (c:=16) (by decide +kernel)
private theorem bt3_16:Segment (truthCheck step 2 truth2 truth3) 16 32:=segChecked (a:=16) (c:=16) (by decide +kernel)
private theorem bt3_32:Segment (truthCheck step 2 truth2 truth3) 32 48:=segChecked (a:=32) (c:=16) (by decide +kernel)
private theorem bt3_48:Segment (truthCheck step 2 truth2 truth3) 48 54:=segChecked (a:=48) (c:=6) (by decide +kernel)
theorem br3_0:Segment (truthCheck step 2 truth2 truth3) 0 54:=(segMerge (segMerge bt3_0 bt3_16) (segMerge bt3_32 bt3_48))
end A5.Interval.Seven

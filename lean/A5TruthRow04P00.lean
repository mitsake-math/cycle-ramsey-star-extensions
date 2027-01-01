import A5TruthData03
import A5TruthData04
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt4_0:Segment (truthCheck step 3 truth3 truth4) 0 16:=segChecked (a:=0) (c:=16) (by decide +kernel)
private theorem bt4_16:Segment (truthCheck step 3 truth3 truth4) 16 32:=segChecked (a:=16) (c:=16) (by decide +kernel)
private theorem bt4_32:Segment (truthCheck step 3 truth3 truth4) 32 48:=segChecked (a:=32) (c:=16) (by decide +kernel)
private theorem bt4_48:Segment (truthCheck step 3 truth3 truth4) 48 64:=segChecked (a:=48) (c:=16) (by decide +kernel)
private theorem bt4_64:Segment (truthCheck step 3 truth3 truth4) 64 80:=segChecked (a:=64) (c:=16) (by decide +kernel)
private theorem bt4_80:Segment (truthCheck step 3 truth3 truth4) 80 96:=segChecked (a:=80) (c:=16) (by decide +kernel)
private theorem bt4_96:Segment (truthCheck step 3 truth3 truth4) 96 112:=segChecked (a:=96) (c:=16) (by decide +kernel)
private theorem bt4_112:Segment (truthCheck step 3 truth3 truth4) 112 128:=segChecked (a:=112) (c:=16) (by decide +kernel)
theorem br4_0:Segment (truthCheck step 3 truth3 truth4) 0 128:=(segMerge (segMerge (segMerge bt4_0 bt4_16) (segMerge bt4_32 bt4_48)) (segMerge (segMerge bt4_64 bt4_80) (segMerge bt4_96 bt4_112)))
end A5.Interval.Seven

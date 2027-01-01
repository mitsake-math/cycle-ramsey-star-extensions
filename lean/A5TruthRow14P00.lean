import A5TruthData13
import A5TruthData14
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt14_0:Segment (truthCheck step 13 truth13 truth14) 0 16:=segChecked (a:=0) (c:=16) (by decide +kernel)
private theorem bt14_16:Segment (truthCheck step 13 truth13 truth14) 16 32:=segChecked (a:=16) (c:=16) (by decide +kernel)
private theorem bt14_32:Segment (truthCheck step 13 truth13 truth14) 32 48:=segChecked (a:=32) (c:=16) (by decide +kernel)
private theorem bt14_48:Segment (truthCheck step 13 truth13 truth14) 48 64:=segChecked (a:=48) (c:=16) (by decide +kernel)
private theorem bt14_64:Segment (truthCheck step 13 truth13 truth14) 64 80:=segChecked (a:=64) (c:=16) (by decide +kernel)
private theorem bt14_80:Segment (truthCheck step 13 truth13 truth14) 80 96:=segChecked (a:=80) (c:=16) (by decide +kernel)
private theorem bt14_96:Segment (truthCheck step 13 truth13 truth14) 96 112:=segChecked (a:=96) (c:=16) (by decide +kernel)
private theorem bt14_112:Segment (truthCheck step 13 truth13 truth14) 112 128:=segChecked (a:=112) (c:=16) (by decide +kernel)
theorem br14_0:Segment (truthCheck step 13 truth13 truth14) 0 128:=(segMerge (segMerge (segMerge bt14_0 bt14_16) (segMerge bt14_32 bt14_48)) (segMerge (segMerge bt14_64 bt14_80) (segMerge bt14_96 bt14_112)))
end A5.Interval.Seven

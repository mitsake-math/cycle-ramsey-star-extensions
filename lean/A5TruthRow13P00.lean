import A5TruthData12
import A5TruthData13
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt13_0:Segment (truthCheck step 12 truth12 truth13) 0 16:=segChecked (a:=0) (c:=16) (by decide +kernel)
private theorem bt13_16:Segment (truthCheck step 12 truth12 truth13) 16 32:=segChecked (a:=16) (c:=16) (by decide +kernel)
private theorem bt13_32:Segment (truthCheck step 12 truth12 truth13) 32 48:=segChecked (a:=32) (c:=16) (by decide +kernel)
private theorem bt13_48:Segment (truthCheck step 12 truth12 truth13) 48 64:=segChecked (a:=48) (c:=16) (by decide +kernel)
private theorem bt13_64:Segment (truthCheck step 12 truth12 truth13) 64 80:=segChecked (a:=64) (c:=16) (by decide +kernel)
private theorem bt13_80:Segment (truthCheck step 12 truth12 truth13) 80 96:=segChecked (a:=80) (c:=16) (by decide +kernel)
private theorem bt13_96:Segment (truthCheck step 12 truth12 truth13) 96 112:=segChecked (a:=96) (c:=16) (by decide +kernel)
private theorem bt13_112:Segment (truthCheck step 12 truth12 truth13) 112 128:=segChecked (a:=112) (c:=16) (by decide +kernel)
theorem br13_0:Segment (truthCheck step 12 truth12 truth13) 0 128:=(segMerge (segMerge (segMerge bt13_0 bt13_16) (segMerge bt13_32 bt13_48)) (segMerge (segMerge bt13_64 bt13_80) (segMerge bt13_96 bt13_112)))
end A5.Interval.Seven

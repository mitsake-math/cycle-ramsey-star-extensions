import A5TruthData11
import A5TruthData12
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt12_0:Segment (truthCheck step 11 truth11 truth12) 0 16:=segChecked (a:=0) (c:=16) (by decide +kernel)
private theorem bt12_16:Segment (truthCheck step 11 truth11 truth12) 16 32:=segChecked (a:=16) (c:=16) (by decide +kernel)
private theorem bt12_32:Segment (truthCheck step 11 truth11 truth12) 32 48:=segChecked (a:=32) (c:=16) (by decide +kernel)
private theorem bt12_48:Segment (truthCheck step 11 truth11 truth12) 48 64:=segChecked (a:=48) (c:=16) (by decide +kernel)
private theorem bt12_64:Segment (truthCheck step 11 truth11 truth12) 64 80:=segChecked (a:=64) (c:=16) (by decide +kernel)
private theorem bt12_80:Segment (truthCheck step 11 truth11 truth12) 80 96:=segChecked (a:=80) (c:=16) (by decide +kernel)
private theorem bt12_96:Segment (truthCheck step 11 truth11 truth12) 96 112:=segChecked (a:=96) (c:=16) (by decide +kernel)
private theorem bt12_112:Segment (truthCheck step 11 truth11 truth12) 112 128:=segChecked (a:=112) (c:=16) (by decide +kernel)
theorem br12_0:Segment (truthCheck step 11 truth11 truth12) 0 128:=(segMerge (segMerge (segMerge bt12_0 bt12_16) (segMerge bt12_32 bt12_48)) (segMerge (segMerge bt12_64 bt12_80) (segMerge bt12_96 bt12_112)))
end A5.Interval.Seven

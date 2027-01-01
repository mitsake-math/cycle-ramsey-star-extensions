import A5TruthData10
import A5TruthData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt11_0:Segment (truthCheck step 10 truth10 truth11) 0 16:=segChecked (a:=0) (c:=16) (by decide +kernel)
private theorem bt11_16:Segment (truthCheck step 10 truth10 truth11) 16 32:=segChecked (a:=16) (c:=16) (by decide +kernel)
private theorem bt11_32:Segment (truthCheck step 10 truth10 truth11) 32 48:=segChecked (a:=32) (c:=16) (by decide +kernel)
private theorem bt11_48:Segment (truthCheck step 10 truth10 truth11) 48 64:=segChecked (a:=48) (c:=16) (by decide +kernel)
private theorem bt11_64:Segment (truthCheck step 10 truth10 truth11) 64 80:=segChecked (a:=64) (c:=16) (by decide +kernel)
private theorem bt11_80:Segment (truthCheck step 10 truth10 truth11) 80 96:=segChecked (a:=80) (c:=16) (by decide +kernel)
private theorem bt11_96:Segment (truthCheck step 10 truth10 truth11) 96 112:=segChecked (a:=96) (c:=16) (by decide +kernel)
private theorem bt11_112:Segment (truthCheck step 10 truth10 truth11) 112 128:=segChecked (a:=112) (c:=16) (by decide +kernel)
theorem br11_0:Segment (truthCheck step 10 truth10 truth11) 0 128:=(segMerge (segMerge (segMerge bt11_0 bt11_16) (segMerge bt11_32 bt11_48)) (segMerge (segMerge bt11_64 bt11_80) (segMerge bt11_96 bt11_112)))
end A5.Interval.Seven

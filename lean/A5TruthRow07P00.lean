import A5TruthData06
import A5TruthData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt7_0:Segment (truthCheck step 6 truth6 truth7) 0 16:=segChecked (a:=0) (c:=16) (by decide +kernel)
private theorem bt7_16:Segment (truthCheck step 6 truth6 truth7) 16 32:=segChecked (a:=16) (c:=16) (by decide +kernel)
private theorem bt7_32:Segment (truthCheck step 6 truth6 truth7) 32 48:=segChecked (a:=32) (c:=16) (by decide +kernel)
private theorem bt7_48:Segment (truthCheck step 6 truth6 truth7) 48 64:=segChecked (a:=48) (c:=16) (by decide +kernel)
private theorem bt7_64:Segment (truthCheck step 6 truth6 truth7) 64 80:=segChecked (a:=64) (c:=16) (by decide +kernel)
private theorem bt7_80:Segment (truthCheck step 6 truth6 truth7) 80 96:=segChecked (a:=80) (c:=16) (by decide +kernel)
private theorem bt7_96:Segment (truthCheck step 6 truth6 truth7) 96 112:=segChecked (a:=96) (c:=16) (by decide +kernel)
private theorem bt7_112:Segment (truthCheck step 6 truth6 truth7) 112 128:=segChecked (a:=112) (c:=16) (by decide +kernel)
theorem br7_0:Segment (truthCheck step 6 truth6 truth7) 0 128:=(segMerge (segMerge (segMerge bt7_0 bt7_16) (segMerge bt7_32 bt7_48)) (segMerge (segMerge bt7_64 bt7_80) (segMerge bt7_96 bt7_112)))
end A5.Interval.Seven

import A5TruthData07
import A5TruthData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt8_0:Segment (truthCheck step 7 truth7 truth8) 0 16:=segChecked (a:=0) (c:=16) (by decide +kernel)
private theorem bt8_16:Segment (truthCheck step 7 truth7 truth8) 16 32:=segChecked (a:=16) (c:=16) (by decide +kernel)
private theorem bt8_32:Segment (truthCheck step 7 truth7 truth8) 32 48:=segChecked (a:=32) (c:=16) (by decide +kernel)
private theorem bt8_48:Segment (truthCheck step 7 truth7 truth8) 48 64:=segChecked (a:=48) (c:=16) (by decide +kernel)
private theorem bt8_64:Segment (truthCheck step 7 truth7 truth8) 64 80:=segChecked (a:=64) (c:=16) (by decide +kernel)
private theorem bt8_80:Segment (truthCheck step 7 truth7 truth8) 80 96:=segChecked (a:=80) (c:=16) (by decide +kernel)
private theorem bt8_96:Segment (truthCheck step 7 truth7 truth8) 96 112:=segChecked (a:=96) (c:=16) (by decide +kernel)
private theorem bt8_112:Segment (truthCheck step 7 truth7 truth8) 112 128:=segChecked (a:=112) (c:=16) (by decide +kernel)
theorem br8_0:Segment (truthCheck step 7 truth7 truth8) 0 128:=(segMerge (segMerge (segMerge bt8_0 bt8_16) (segMerge bt8_32 bt8_48)) (segMerge (segMerge bt8_64 bt8_80) (segMerge bt8_96 bt8_112)))
end A5.Interval.Seven

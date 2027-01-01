import A5TruthData08
import A5TruthData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt9_0:Segment (truthCheck step 8 truth8 truth9) 0 16:=segChecked (a:=0) (c:=16) (by decide +kernel)
private theorem bt9_16:Segment (truthCheck step 8 truth8 truth9) 16 32:=segChecked (a:=16) (c:=16) (by decide +kernel)
private theorem bt9_32:Segment (truthCheck step 8 truth8 truth9) 32 48:=segChecked (a:=32) (c:=16) (by decide +kernel)
private theorem bt9_48:Segment (truthCheck step 8 truth8 truth9) 48 64:=segChecked (a:=48) (c:=16) (by decide +kernel)
private theorem bt9_64:Segment (truthCheck step 8 truth8 truth9) 64 80:=segChecked (a:=64) (c:=16) (by decide +kernel)
private theorem bt9_80:Segment (truthCheck step 8 truth8 truth9) 80 96:=segChecked (a:=80) (c:=16) (by decide +kernel)
private theorem bt9_96:Segment (truthCheck step 8 truth8 truth9) 96 112:=segChecked (a:=96) (c:=16) (by decide +kernel)
private theorem bt9_112:Segment (truthCheck step 8 truth8 truth9) 112 128:=segChecked (a:=112) (c:=16) (by decide +kernel)
theorem br9_0:Segment (truthCheck step 8 truth8 truth9) 0 128:=(segMerge (segMerge (segMerge bt9_0 bt9_16) (segMerge bt9_32 bt9_48)) (segMerge (segMerge bt9_64 bt9_80) (segMerge bt9_96 bt9_112)))
end A5.Interval.Seven

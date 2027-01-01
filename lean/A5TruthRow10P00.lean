import A5TruthData09
import A5TruthData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt10_0:Segment (truthCheck step 9 truth9 truth10) 0 16:=segChecked (a:=0) (c:=16) (by decide +kernel)
private theorem bt10_16:Segment (truthCheck step 9 truth9 truth10) 16 32:=segChecked (a:=16) (c:=16) (by decide +kernel)
private theorem bt10_32:Segment (truthCheck step 9 truth9 truth10) 32 48:=segChecked (a:=32) (c:=16) (by decide +kernel)
private theorem bt10_48:Segment (truthCheck step 9 truth9 truth10) 48 64:=segChecked (a:=48) (c:=16) (by decide +kernel)
private theorem bt10_64:Segment (truthCheck step 9 truth9 truth10) 64 80:=segChecked (a:=64) (c:=16) (by decide +kernel)
private theorem bt10_80:Segment (truthCheck step 9 truth9 truth10) 80 96:=segChecked (a:=80) (c:=16) (by decide +kernel)
private theorem bt10_96:Segment (truthCheck step 9 truth9 truth10) 96 112:=segChecked (a:=96) (c:=16) (by decide +kernel)
private theorem bt10_112:Segment (truthCheck step 9 truth9 truth10) 112 128:=segChecked (a:=112) (c:=16) (by decide +kernel)
theorem br10_0:Segment (truthCheck step 9 truth9 truth10) 0 128:=(segMerge (segMerge (segMerge bt10_0 bt10_16) (segMerge bt10_32 bt10_48)) (segMerge (segMerge bt10_64 bt10_80) (segMerge bt10_96 bt10_112)))
end A5.Interval.Seven

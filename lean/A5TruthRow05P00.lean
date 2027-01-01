import A5TruthData04
import A5TruthData05
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt5_0:Segment (truthCheck step 4 truth4 truth5) 0 16:=segChecked (a:=0) (c:=16) (by decide +kernel)
private theorem bt5_16:Segment (truthCheck step 4 truth4 truth5) 16 32:=segChecked (a:=16) (c:=16) (by decide +kernel)
private theorem bt5_32:Segment (truthCheck step 4 truth4 truth5) 32 48:=segChecked (a:=32) (c:=16) (by decide +kernel)
private theorem bt5_48:Segment (truthCheck step 4 truth4 truth5) 48 64:=segChecked (a:=48) (c:=16) (by decide +kernel)
private theorem bt5_64:Segment (truthCheck step 4 truth4 truth5) 64 80:=segChecked (a:=64) (c:=16) (by decide +kernel)
private theorem bt5_80:Segment (truthCheck step 4 truth4 truth5) 80 96:=segChecked (a:=80) (c:=16) (by decide +kernel)
private theorem bt5_96:Segment (truthCheck step 4 truth4 truth5) 96 112:=segChecked (a:=96) (c:=16) (by decide +kernel)
private theorem bt5_112:Segment (truthCheck step 4 truth4 truth5) 112 128:=segChecked (a:=112) (c:=16) (by decide +kernel)
theorem br5_0:Segment (truthCheck step 4 truth4 truth5) 0 128:=(segMerge (segMerge (segMerge bt5_0 bt5_16) (segMerge bt5_32 bt5_48)) (segMerge (segMerge bt5_64 bt5_80) (segMerge bt5_96 bt5_112)))
end A5.Interval.Seven

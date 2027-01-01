import A5TruthData05
import A5TruthData06
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt6_0:Segment (truthCheck step 5 truth5 truth6) 0 16:=segChecked (a:=0) (c:=16) (by decide +kernel)
private theorem bt6_16:Segment (truthCheck step 5 truth5 truth6) 16 32:=segChecked (a:=16) (c:=16) (by decide +kernel)
private theorem bt6_32:Segment (truthCheck step 5 truth5 truth6) 32 48:=segChecked (a:=32) (c:=16) (by decide +kernel)
private theorem bt6_48:Segment (truthCheck step 5 truth5 truth6) 48 64:=segChecked (a:=48) (c:=16) (by decide +kernel)
private theorem bt6_64:Segment (truthCheck step 5 truth5 truth6) 64 80:=segChecked (a:=64) (c:=16) (by decide +kernel)
private theorem bt6_80:Segment (truthCheck step 5 truth5 truth6) 80 96:=segChecked (a:=80) (c:=16) (by decide +kernel)
private theorem bt6_96:Segment (truthCheck step 5 truth5 truth6) 96 112:=segChecked (a:=96) (c:=16) (by decide +kernel)
private theorem bt6_112:Segment (truthCheck step 5 truth5 truth6) 112 128:=segChecked (a:=112) (c:=16) (by decide +kernel)
theorem br6_0:Segment (truthCheck step 5 truth5 truth6) 0 128:=(segMerge (segMerge (segMerge bt6_0 bt6_16) (segMerge bt6_32 bt6_48)) (segMerge (segMerge bt6_64 bt6_80) (segMerge bt6_96 bt6_112)))
end A5.Interval.Seven

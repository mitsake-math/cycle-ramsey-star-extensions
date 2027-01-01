import A5TruthData05
import A5TruthData06
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt6_128:Segment (truthCheck step 5 truth5 truth6) 128 144:=segChecked (a:=128) (c:=16) (by decide +kernel)
private theorem bt6_144:Segment (truthCheck step 5 truth5 truth6) 144 160:=segChecked (a:=144) (c:=16) (by decide +kernel)
private theorem bt6_160:Segment (truthCheck step 5 truth5 truth6) 160 176:=segChecked (a:=160) (c:=16) (by decide +kernel)
private theorem bt6_176:Segment (truthCheck step 5 truth5 truth6) 176 192:=segChecked (a:=176) (c:=16) (by decide +kernel)
private theorem bt6_192:Segment (truthCheck step 5 truth5 truth6) 192 208:=segChecked (a:=192) (c:=16) (by decide +kernel)
private theorem bt6_208:Segment (truthCheck step 5 truth5 truth6) 208 224:=segChecked (a:=208) (c:=16) (by decide +kernel)
private theorem bt6_224:Segment (truthCheck step 5 truth5 truth6) 224 240:=segChecked (a:=224) (c:=16) (by decide +kernel)
private theorem bt6_240:Segment (truthCheck step 5 truth5 truth6) 240 256:=segChecked (a:=240) (c:=16) (by decide +kernel)
theorem br6_128:Segment (truthCheck step 5 truth5 truth6) 128 256:=(segMerge (segMerge (segMerge bt6_128 bt6_144) (segMerge bt6_160 bt6_176)) (segMerge (segMerge bt6_192 bt6_208) (segMerge bt6_224 bt6_240)))
end A5.Interval.Seven

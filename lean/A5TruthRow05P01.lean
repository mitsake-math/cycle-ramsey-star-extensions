import A5TruthData04
import A5TruthData05
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt5_128:Segment (truthCheck step 4 truth4 truth5) 128 144:=segChecked (a:=128) (c:=16) (by decide +kernel)
private theorem bt5_144:Segment (truthCheck step 4 truth4 truth5) 144 160:=segChecked (a:=144) (c:=16) (by decide +kernel)
private theorem bt5_160:Segment (truthCheck step 4 truth4 truth5) 160 176:=segChecked (a:=160) (c:=16) (by decide +kernel)
private theorem bt5_176:Segment (truthCheck step 4 truth4 truth5) 176 192:=segChecked (a:=176) (c:=16) (by decide +kernel)
private theorem bt5_192:Segment (truthCheck step 4 truth4 truth5) 192 208:=segChecked (a:=192) (c:=16) (by decide +kernel)
private theorem bt5_208:Segment (truthCheck step 4 truth4 truth5) 208 224:=segChecked (a:=208) (c:=16) (by decide +kernel)
private theorem bt5_224:Segment (truthCheck step 4 truth4 truth5) 224 240:=segChecked (a:=224) (c:=16) (by decide +kernel)
private theorem bt5_240:Segment (truthCheck step 4 truth4 truth5) 240 256:=segChecked (a:=240) (c:=16) (by decide +kernel)
theorem br5_128:Segment (truthCheck step 4 truth4 truth5) 128 256:=(segMerge (segMerge (segMerge bt5_128 bt5_144) (segMerge bt5_160 bt5_176)) (segMerge (segMerge bt5_192 bt5_208) (segMerge bt5_224 bt5_240)))
end A5.Interval.Seven

import A5TruthData12
import A5TruthData13
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt13_128:Segment (truthCheck step 12 truth12 truth13) 128 144:=segChecked (a:=128) (c:=16) (by decide +kernel)
private theorem bt13_144:Segment (truthCheck step 12 truth12 truth13) 144 160:=segChecked (a:=144) (c:=16) (by decide +kernel)
private theorem bt13_160:Segment (truthCheck step 12 truth12 truth13) 160 176:=segChecked (a:=160) (c:=16) (by decide +kernel)
private theorem bt13_176:Segment (truthCheck step 12 truth12 truth13) 176 192:=segChecked (a:=176) (c:=16) (by decide +kernel)
private theorem bt13_192:Segment (truthCheck step 12 truth12 truth13) 192 208:=segChecked (a:=192) (c:=16) (by decide +kernel)
private theorem bt13_208:Segment (truthCheck step 12 truth12 truth13) 208 224:=segChecked (a:=208) (c:=16) (by decide +kernel)
private theorem bt13_224:Segment (truthCheck step 12 truth12 truth13) 224 240:=segChecked (a:=224) (c:=16) (by decide +kernel)
private theorem bt13_240:Segment (truthCheck step 12 truth12 truth13) 240 256:=segChecked (a:=240) (c:=16) (by decide +kernel)
theorem br13_128:Segment (truthCheck step 12 truth12 truth13) 128 256:=(segMerge (segMerge (segMerge bt13_128 bt13_144) (segMerge bt13_160 bt13_176)) (segMerge (segMerge bt13_192 bt13_208) (segMerge bt13_224 bt13_240)))
end A5.Interval.Seven

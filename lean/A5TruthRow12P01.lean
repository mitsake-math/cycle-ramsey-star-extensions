import A5TruthData11
import A5TruthData12
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt12_128:Segment (truthCheck step 11 truth11 truth12) 128 144:=segChecked (a:=128) (c:=16) (by decide +kernel)
private theorem bt12_144:Segment (truthCheck step 11 truth11 truth12) 144 160:=segChecked (a:=144) (c:=16) (by decide +kernel)
private theorem bt12_160:Segment (truthCheck step 11 truth11 truth12) 160 176:=segChecked (a:=160) (c:=16) (by decide +kernel)
private theorem bt12_176:Segment (truthCheck step 11 truth11 truth12) 176 192:=segChecked (a:=176) (c:=16) (by decide +kernel)
private theorem bt12_192:Segment (truthCheck step 11 truth11 truth12) 192 208:=segChecked (a:=192) (c:=16) (by decide +kernel)
private theorem bt12_208:Segment (truthCheck step 11 truth11 truth12) 208 224:=segChecked (a:=208) (c:=16) (by decide +kernel)
private theorem bt12_224:Segment (truthCheck step 11 truth11 truth12) 224 240:=segChecked (a:=224) (c:=16) (by decide +kernel)
private theorem bt12_240:Segment (truthCheck step 11 truth11 truth12) 240 256:=segChecked (a:=240) (c:=16) (by decide +kernel)
theorem br12_128:Segment (truthCheck step 11 truth11 truth12) 128 256:=(segMerge (segMerge (segMerge bt12_128 bt12_144) (segMerge bt12_160 bt12_176)) (segMerge (segMerge bt12_192 bt12_208) (segMerge bt12_224 bt12_240)))
end A5.Interval.Seven

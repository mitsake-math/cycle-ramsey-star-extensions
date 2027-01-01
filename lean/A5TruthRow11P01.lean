import A5TruthData10
import A5TruthData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt11_128:Segment (truthCheck step 10 truth10 truth11) 128 144:=segChecked (a:=128) (c:=16) (by decide +kernel)
private theorem bt11_144:Segment (truthCheck step 10 truth10 truth11) 144 160:=segChecked (a:=144) (c:=16) (by decide +kernel)
private theorem bt11_160:Segment (truthCheck step 10 truth10 truth11) 160 176:=segChecked (a:=160) (c:=16) (by decide +kernel)
private theorem bt11_176:Segment (truthCheck step 10 truth10 truth11) 176 192:=segChecked (a:=176) (c:=16) (by decide +kernel)
private theorem bt11_192:Segment (truthCheck step 10 truth10 truth11) 192 208:=segChecked (a:=192) (c:=16) (by decide +kernel)
private theorem bt11_208:Segment (truthCheck step 10 truth10 truth11) 208 224:=segChecked (a:=208) (c:=16) (by decide +kernel)
private theorem bt11_224:Segment (truthCheck step 10 truth10 truth11) 224 240:=segChecked (a:=224) (c:=16) (by decide +kernel)
private theorem bt11_240:Segment (truthCheck step 10 truth10 truth11) 240 256:=segChecked (a:=240) (c:=16) (by decide +kernel)
theorem br11_128:Segment (truthCheck step 10 truth10 truth11) 128 256:=(segMerge (segMerge (segMerge bt11_128 bt11_144) (segMerge bt11_160 bt11_176)) (segMerge (segMerge bt11_192 bt11_208) (segMerge bt11_224 bt11_240)))
end A5.Interval.Seven

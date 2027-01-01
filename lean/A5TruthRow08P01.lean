import A5TruthData07
import A5TruthData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt8_128:Segment (truthCheck step 7 truth7 truth8) 128 144:=segChecked (a:=128) (c:=16) (by decide +kernel)
private theorem bt8_144:Segment (truthCheck step 7 truth7 truth8) 144 160:=segChecked (a:=144) (c:=16) (by decide +kernel)
private theorem bt8_160:Segment (truthCheck step 7 truth7 truth8) 160 176:=segChecked (a:=160) (c:=16) (by decide +kernel)
private theorem bt8_176:Segment (truthCheck step 7 truth7 truth8) 176 192:=segChecked (a:=176) (c:=16) (by decide +kernel)
private theorem bt8_192:Segment (truthCheck step 7 truth7 truth8) 192 208:=segChecked (a:=192) (c:=16) (by decide +kernel)
private theorem bt8_208:Segment (truthCheck step 7 truth7 truth8) 208 224:=segChecked (a:=208) (c:=16) (by decide +kernel)
private theorem bt8_224:Segment (truthCheck step 7 truth7 truth8) 224 240:=segChecked (a:=224) (c:=16) (by decide +kernel)
private theorem bt8_240:Segment (truthCheck step 7 truth7 truth8) 240 256:=segChecked (a:=240) (c:=16) (by decide +kernel)
theorem br8_128:Segment (truthCheck step 7 truth7 truth8) 128 256:=(segMerge (segMerge (segMerge bt8_128 bt8_144) (segMerge bt8_160 bt8_176)) (segMerge (segMerge bt8_192 bt8_208) (segMerge bt8_224 bt8_240)))
end A5.Interval.Seven

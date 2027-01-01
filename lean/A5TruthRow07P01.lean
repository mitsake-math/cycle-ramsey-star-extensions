import A5TruthData06
import A5TruthData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt7_128:Segment (truthCheck step 6 truth6 truth7) 128 144:=segChecked (a:=128) (c:=16) (by decide +kernel)
private theorem bt7_144:Segment (truthCheck step 6 truth6 truth7) 144 160:=segChecked (a:=144) (c:=16) (by decide +kernel)
private theorem bt7_160:Segment (truthCheck step 6 truth6 truth7) 160 176:=segChecked (a:=160) (c:=16) (by decide +kernel)
private theorem bt7_176:Segment (truthCheck step 6 truth6 truth7) 176 192:=segChecked (a:=176) (c:=16) (by decide +kernel)
private theorem bt7_192:Segment (truthCheck step 6 truth6 truth7) 192 208:=segChecked (a:=192) (c:=16) (by decide +kernel)
private theorem bt7_208:Segment (truthCheck step 6 truth6 truth7) 208 224:=segChecked (a:=208) (c:=16) (by decide +kernel)
private theorem bt7_224:Segment (truthCheck step 6 truth6 truth7) 224 240:=segChecked (a:=224) (c:=16) (by decide +kernel)
private theorem bt7_240:Segment (truthCheck step 6 truth6 truth7) 240 256:=segChecked (a:=240) (c:=16) (by decide +kernel)
theorem br7_128:Segment (truthCheck step 6 truth6 truth7) 128 256:=(segMerge (segMerge (segMerge bt7_128 bt7_144) (segMerge bt7_160 bt7_176)) (segMerge (segMerge bt7_192 bt7_208) (segMerge bt7_224 bt7_240)))
end A5.Interval.Seven

import A5TruthData09
import A5TruthData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt10_128:Segment (truthCheck step 9 truth9 truth10) 128 144:=segChecked (a:=128) (c:=16) (by decide +kernel)
private theorem bt10_144:Segment (truthCheck step 9 truth9 truth10) 144 160:=segChecked (a:=144) (c:=16) (by decide +kernel)
private theorem bt10_160:Segment (truthCheck step 9 truth9 truth10) 160 176:=segChecked (a:=160) (c:=16) (by decide +kernel)
private theorem bt10_176:Segment (truthCheck step 9 truth9 truth10) 176 192:=segChecked (a:=176) (c:=16) (by decide +kernel)
private theorem bt10_192:Segment (truthCheck step 9 truth9 truth10) 192 208:=segChecked (a:=192) (c:=16) (by decide +kernel)
private theorem bt10_208:Segment (truthCheck step 9 truth9 truth10) 208 224:=segChecked (a:=208) (c:=16) (by decide +kernel)
private theorem bt10_224:Segment (truthCheck step 9 truth9 truth10) 224 240:=segChecked (a:=224) (c:=16) (by decide +kernel)
private theorem bt10_240:Segment (truthCheck step 9 truth9 truth10) 240 256:=segChecked (a:=240) (c:=16) (by decide +kernel)
theorem br10_128:Segment (truthCheck step 9 truth9 truth10) 128 256:=(segMerge (segMerge (segMerge bt10_128 bt10_144) (segMerge bt10_160 bt10_176)) (segMerge (segMerge bt10_192 bt10_208) (segMerge bt10_224 bt10_240)))
end A5.Interval.Seven

import A5TruthData08
import A5TruthData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt9_128:Segment (truthCheck step 8 truth8 truth9) 128 144:=segChecked (a:=128) (c:=16) (by decide +kernel)
private theorem bt9_144:Segment (truthCheck step 8 truth8 truth9) 144 160:=segChecked (a:=144) (c:=16) (by decide +kernel)
private theorem bt9_160:Segment (truthCheck step 8 truth8 truth9) 160 176:=segChecked (a:=160) (c:=16) (by decide +kernel)
private theorem bt9_176:Segment (truthCheck step 8 truth8 truth9) 176 192:=segChecked (a:=176) (c:=16) (by decide +kernel)
private theorem bt9_192:Segment (truthCheck step 8 truth8 truth9) 192 208:=segChecked (a:=192) (c:=16) (by decide +kernel)
private theorem bt9_208:Segment (truthCheck step 8 truth8 truth9) 208 224:=segChecked (a:=208) (c:=16) (by decide +kernel)
private theorem bt9_224:Segment (truthCheck step 8 truth8 truth9) 224 240:=segChecked (a:=224) (c:=16) (by decide +kernel)
private theorem bt9_240:Segment (truthCheck step 8 truth8 truth9) 240 256:=segChecked (a:=240) (c:=16) (by decide +kernel)
theorem br9_128:Segment (truthCheck step 8 truth8 truth9) 128 256:=(segMerge (segMerge (segMerge bt9_128 bt9_144) (segMerge bt9_160 bt9_176)) (segMerge (segMerge bt9_192 bt9_208) (segMerge bt9_224 bt9_240)))
end A5.Interval.Seven

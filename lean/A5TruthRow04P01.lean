import A5TruthData03
import A5TruthData04
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt4_128:Segment (truthCheck step 3 truth3 truth4) 128 144:=segChecked (a:=128) (c:=16) (by decide +kernel)
private theorem bt4_144:Segment (truthCheck step 3 truth3 truth4) 144 160:=segChecked (a:=144) (c:=16) (by decide +kernel)
private theorem bt4_160:Segment (truthCheck step 3 truth3 truth4) 160 176:=segChecked (a:=160) (c:=16) (by decide +kernel)
private theorem bt4_176:Segment (truthCheck step 3 truth3 truth4) 176 192:=segChecked (a:=176) (c:=16) (by decide +kernel)
private theorem bt4_192:Segment (truthCheck step 3 truth3 truth4) 192 208:=segChecked (a:=192) (c:=16) (by decide +kernel)
private theorem bt4_208:Segment (truthCheck step 3 truth3 truth4) 208 224:=segChecked (a:=208) (c:=16) (by decide +kernel)
private theorem bt4_224:Segment (truthCheck step 3 truth3 truth4) 224 230:=segChecked (a:=224) (c:=6) (by decide +kernel)
theorem br4_128:Segment (truthCheck step 3 truth3 truth4) 128 230:=(segMerge (segMerge bt4_128 (segMerge bt4_144 bt4_160)) (segMerge (segMerge bt4_176 bt4_192) (segMerge bt4_208 bt4_224)))
end A5.Interval.Seven

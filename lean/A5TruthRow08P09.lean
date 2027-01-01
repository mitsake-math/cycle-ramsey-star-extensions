import A5TruthData07
import A5TruthData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt8_1152:Segment (truthCheck step 7 truth7 truth8) 1152 1168:=segChecked (a:=1152) (c:=16) (by decide +kernel)
private theorem bt8_1168:Segment (truthCheck step 7 truth7 truth8) 1168 1184:=segChecked (a:=1168) (c:=16) (by decide +kernel)
private theorem bt8_1184:Segment (truthCheck step 7 truth7 truth8) 1184 1200:=segChecked (a:=1184) (c:=16) (by decide +kernel)
private theorem bt8_1200:Segment (truthCheck step 7 truth7 truth8) 1200 1216:=segChecked (a:=1200) (c:=16) (by decide +kernel)
private theorem bt8_1216:Segment (truthCheck step 7 truth7 truth8) 1216 1232:=segChecked (a:=1216) (c:=16) (by decide +kernel)
private theorem bt8_1232:Segment (truthCheck step 7 truth7 truth8) 1232 1248:=segChecked (a:=1232) (c:=16) (by decide +kernel)
private theorem bt8_1248:Segment (truthCheck step 7 truth7 truth8) 1248 1264:=segChecked (a:=1248) (c:=16) (by decide +kernel)
private theorem bt8_1264:Segment (truthCheck step 7 truth7 truth8) 1264 1280:=segChecked (a:=1264) (c:=16) (by decide +kernel)
theorem br8_1152:Segment (truthCheck step 7 truth7 truth8) 1152 1280:=(segMerge (segMerge (segMerge bt8_1152 bt8_1168) (segMerge bt8_1184 bt8_1200)) (segMerge (segMerge bt8_1216 bt8_1232) (segMerge bt8_1248 bt8_1264)))
end A5.Interval.Seven

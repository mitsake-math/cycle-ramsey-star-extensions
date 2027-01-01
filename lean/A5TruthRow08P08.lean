import A5TruthData07
import A5TruthData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt8_1024:Segment (truthCheck step 7 truth7 truth8) 1024 1040:=segChecked (a:=1024) (c:=16) (by decide +kernel)
private theorem bt8_1040:Segment (truthCheck step 7 truth7 truth8) 1040 1056:=segChecked (a:=1040) (c:=16) (by decide +kernel)
private theorem bt8_1056:Segment (truthCheck step 7 truth7 truth8) 1056 1072:=segChecked (a:=1056) (c:=16) (by decide +kernel)
private theorem bt8_1072:Segment (truthCheck step 7 truth7 truth8) 1072 1088:=segChecked (a:=1072) (c:=16) (by decide +kernel)
private theorem bt8_1088:Segment (truthCheck step 7 truth7 truth8) 1088 1104:=segChecked (a:=1088) (c:=16) (by decide +kernel)
private theorem bt8_1104:Segment (truthCheck step 7 truth7 truth8) 1104 1120:=segChecked (a:=1104) (c:=16) (by decide +kernel)
private theorem bt8_1120:Segment (truthCheck step 7 truth7 truth8) 1120 1136:=segChecked (a:=1120) (c:=16) (by decide +kernel)
private theorem bt8_1136:Segment (truthCheck step 7 truth7 truth8) 1136 1152:=segChecked (a:=1136) (c:=16) (by decide +kernel)
theorem br8_1024:Segment (truthCheck step 7 truth7 truth8) 1024 1152:=(segMerge (segMerge (segMerge bt8_1024 bt8_1040) (segMerge bt8_1056 bt8_1072)) (segMerge (segMerge bt8_1088 bt8_1104) (segMerge bt8_1120 bt8_1136)))
end A5.Interval.Seven

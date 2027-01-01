import A5TruthData06
import A5TruthData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt7_1024:Segment (truthCheck step 6 truth6 truth7) 1024 1040:=segChecked (a:=1024) (c:=16) (by decide +kernel)
private theorem bt7_1040:Segment (truthCheck step 6 truth6 truth7) 1040 1056:=segChecked (a:=1040) (c:=16) (by decide +kernel)
private theorem bt7_1056:Segment (truthCheck step 6 truth6 truth7) 1056 1072:=segChecked (a:=1056) (c:=16) (by decide +kernel)
private theorem bt7_1072:Segment (truthCheck step 6 truth6 truth7) 1072 1088:=segChecked (a:=1072) (c:=16) (by decide +kernel)
private theorem bt7_1088:Segment (truthCheck step 6 truth6 truth7) 1088 1104:=segChecked (a:=1088) (c:=16) (by decide +kernel)
private theorem bt7_1104:Segment (truthCheck step 6 truth6 truth7) 1104 1120:=segChecked (a:=1104) (c:=16) (by decide +kernel)
private theorem bt7_1120:Segment (truthCheck step 6 truth6 truth7) 1120 1136:=segChecked (a:=1120) (c:=16) (by decide +kernel)
private theorem bt7_1136:Segment (truthCheck step 6 truth6 truth7) 1136 1152:=segChecked (a:=1136) (c:=16) (by decide +kernel)
theorem br7_1024:Segment (truthCheck step 6 truth6 truth7) 1024 1152:=(segMerge (segMerge (segMerge bt7_1024 bt7_1040) (segMerge bt7_1056 bt7_1072)) (segMerge (segMerge bt7_1088 bt7_1104) (segMerge bt7_1120 bt7_1136)))
end A5.Interval.Seven

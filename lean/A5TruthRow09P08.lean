import A5TruthData08
import A5TruthData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt9_1024:Segment (truthCheck step 8 truth8 truth9) 1024 1040:=segChecked (a:=1024) (c:=16) (by decide +kernel)
private theorem bt9_1040:Segment (truthCheck step 8 truth8 truth9) 1040 1056:=segChecked (a:=1040) (c:=16) (by decide +kernel)
private theorem bt9_1056:Segment (truthCheck step 8 truth8 truth9) 1056 1072:=segChecked (a:=1056) (c:=16) (by decide +kernel)
private theorem bt9_1072:Segment (truthCheck step 8 truth8 truth9) 1072 1088:=segChecked (a:=1072) (c:=16) (by decide +kernel)
private theorem bt9_1088:Segment (truthCheck step 8 truth8 truth9) 1088 1104:=segChecked (a:=1088) (c:=16) (by decide +kernel)
private theorem bt9_1104:Segment (truthCheck step 8 truth8 truth9) 1104 1116:=segChecked (a:=1104) (c:=12) (by decide +kernel)
theorem br9_1024:Segment (truthCheck step 8 truth8 truth9) 1024 1116:=(segMerge (segMerge bt9_1024 (segMerge bt9_1040 bt9_1056)) (segMerge bt9_1072 (segMerge bt9_1088 bt9_1104)))
end A5.Interval.Seven

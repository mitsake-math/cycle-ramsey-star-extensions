import A5TruthData06
import A5TruthData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt7_896:Segment (truthCheck step 6 truth6 truth7) 896 912:=segChecked (a:=896) (c:=16) (by decide +kernel)
private theorem bt7_912:Segment (truthCheck step 6 truth6 truth7) 912 928:=segChecked (a:=912) (c:=16) (by decide +kernel)
private theorem bt7_928:Segment (truthCheck step 6 truth6 truth7) 928 944:=segChecked (a:=928) (c:=16) (by decide +kernel)
private theorem bt7_944:Segment (truthCheck step 6 truth6 truth7) 944 960:=segChecked (a:=944) (c:=16) (by decide +kernel)
private theorem bt7_960:Segment (truthCheck step 6 truth6 truth7) 960 976:=segChecked (a:=960) (c:=16) (by decide +kernel)
private theorem bt7_976:Segment (truthCheck step 6 truth6 truth7) 976 992:=segChecked (a:=976) (c:=16) (by decide +kernel)
private theorem bt7_992:Segment (truthCheck step 6 truth6 truth7) 992 1008:=segChecked (a:=992) (c:=16) (by decide +kernel)
private theorem bt7_1008:Segment (truthCheck step 6 truth6 truth7) 1008 1024:=segChecked (a:=1008) (c:=16) (by decide +kernel)
theorem br7_896:Segment (truthCheck step 6 truth6 truth7) 896 1024:=(segMerge (segMerge (segMerge bt7_896 bt7_912) (segMerge bt7_928 bt7_944)) (segMerge (segMerge bt7_960 bt7_976) (segMerge bt7_992 bt7_1008)))
end A5.Interval.Seven

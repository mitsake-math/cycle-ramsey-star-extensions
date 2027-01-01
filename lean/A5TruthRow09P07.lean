import A5TruthData08
import A5TruthData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt9_896:Segment (truthCheck step 8 truth8 truth9) 896 912:=segChecked (a:=896) (c:=16) (by decide +kernel)
private theorem bt9_912:Segment (truthCheck step 8 truth8 truth9) 912 928:=segChecked (a:=912) (c:=16) (by decide +kernel)
private theorem bt9_928:Segment (truthCheck step 8 truth8 truth9) 928 944:=segChecked (a:=928) (c:=16) (by decide +kernel)
private theorem bt9_944:Segment (truthCheck step 8 truth8 truth9) 944 960:=segChecked (a:=944) (c:=16) (by decide +kernel)
private theorem bt9_960:Segment (truthCheck step 8 truth8 truth9) 960 976:=segChecked (a:=960) (c:=16) (by decide +kernel)
private theorem bt9_976:Segment (truthCheck step 8 truth8 truth9) 976 992:=segChecked (a:=976) (c:=16) (by decide +kernel)
private theorem bt9_992:Segment (truthCheck step 8 truth8 truth9) 992 1008:=segChecked (a:=992) (c:=16) (by decide +kernel)
private theorem bt9_1008:Segment (truthCheck step 8 truth8 truth9) 1008 1024:=segChecked (a:=1008) (c:=16) (by decide +kernel)
theorem br9_896:Segment (truthCheck step 8 truth8 truth9) 896 1024:=(segMerge (segMerge (segMerge bt9_896 bt9_912) (segMerge bt9_928 bt9_944)) (segMerge (segMerge bt9_960 bt9_976) (segMerge bt9_992 bt9_1008)))
end A5.Interval.Seven

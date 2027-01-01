import A5TruthData07
import A5TruthData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt8_896:Segment (truthCheck step 7 truth7 truth8) 896 912:=segChecked (a:=896) (c:=16) (by decide +kernel)
private theorem bt8_912:Segment (truthCheck step 7 truth7 truth8) 912 928:=segChecked (a:=912) (c:=16) (by decide +kernel)
private theorem bt8_928:Segment (truthCheck step 7 truth7 truth8) 928 944:=segChecked (a:=928) (c:=16) (by decide +kernel)
private theorem bt8_944:Segment (truthCheck step 7 truth7 truth8) 944 960:=segChecked (a:=944) (c:=16) (by decide +kernel)
private theorem bt8_960:Segment (truthCheck step 7 truth7 truth8) 960 976:=segChecked (a:=960) (c:=16) (by decide +kernel)
private theorem bt8_976:Segment (truthCheck step 7 truth7 truth8) 976 992:=segChecked (a:=976) (c:=16) (by decide +kernel)
private theorem bt8_992:Segment (truthCheck step 7 truth7 truth8) 992 1008:=segChecked (a:=992) (c:=16) (by decide +kernel)
private theorem bt8_1008:Segment (truthCheck step 7 truth7 truth8) 1008 1024:=segChecked (a:=1008) (c:=16) (by decide +kernel)
theorem br8_896:Segment (truthCheck step 7 truth7 truth8) 896 1024:=(segMerge (segMerge (segMerge bt8_896 bt8_912) (segMerge bt8_928 bt8_944)) (segMerge (segMerge bt8_960 bt8_976) (segMerge bt8_992 bt8_1008)))
end A5.Interval.Seven

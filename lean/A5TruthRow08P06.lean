import A5TruthData07
import A5TruthData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt8_768:Segment (truthCheck step 7 truth7 truth8) 768 784:=segChecked (a:=768) (c:=16) (by decide +kernel)
private theorem bt8_784:Segment (truthCheck step 7 truth7 truth8) 784 800:=segChecked (a:=784) (c:=16) (by decide +kernel)
private theorem bt8_800:Segment (truthCheck step 7 truth7 truth8) 800 816:=segChecked (a:=800) (c:=16) (by decide +kernel)
private theorem bt8_816:Segment (truthCheck step 7 truth7 truth8) 816 832:=segChecked (a:=816) (c:=16) (by decide +kernel)
private theorem bt8_832:Segment (truthCheck step 7 truth7 truth8) 832 848:=segChecked (a:=832) (c:=16) (by decide +kernel)
private theorem bt8_848:Segment (truthCheck step 7 truth7 truth8) 848 864:=segChecked (a:=848) (c:=16) (by decide +kernel)
private theorem bt8_864:Segment (truthCheck step 7 truth7 truth8) 864 880:=segChecked (a:=864) (c:=16) (by decide +kernel)
private theorem bt8_880:Segment (truthCheck step 7 truth7 truth8) 880 896:=segChecked (a:=880) (c:=16) (by decide +kernel)
theorem br8_768:Segment (truthCheck step 7 truth7 truth8) 768 896:=(segMerge (segMerge (segMerge bt8_768 bt8_784) (segMerge bt8_800 bt8_816)) (segMerge (segMerge bt8_832 bt8_848) (segMerge bt8_864 bt8_880)))
end A5.Interval.Seven

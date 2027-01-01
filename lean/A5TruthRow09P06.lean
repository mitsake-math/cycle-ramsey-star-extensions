import A5TruthData08
import A5TruthData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt9_768:Segment (truthCheck step 8 truth8 truth9) 768 784:=segChecked (a:=768) (c:=16) (by decide +kernel)
private theorem bt9_784:Segment (truthCheck step 8 truth8 truth9) 784 800:=segChecked (a:=784) (c:=16) (by decide +kernel)
private theorem bt9_800:Segment (truthCheck step 8 truth8 truth9) 800 816:=segChecked (a:=800) (c:=16) (by decide +kernel)
private theorem bt9_816:Segment (truthCheck step 8 truth8 truth9) 816 832:=segChecked (a:=816) (c:=16) (by decide +kernel)
private theorem bt9_832:Segment (truthCheck step 8 truth8 truth9) 832 848:=segChecked (a:=832) (c:=16) (by decide +kernel)
private theorem bt9_848:Segment (truthCheck step 8 truth8 truth9) 848 864:=segChecked (a:=848) (c:=16) (by decide +kernel)
private theorem bt9_864:Segment (truthCheck step 8 truth8 truth9) 864 880:=segChecked (a:=864) (c:=16) (by decide +kernel)
private theorem bt9_880:Segment (truthCheck step 8 truth8 truth9) 880 896:=segChecked (a:=880) (c:=16) (by decide +kernel)
theorem br9_768:Segment (truthCheck step 8 truth8 truth9) 768 896:=(segMerge (segMerge (segMerge bt9_768 bt9_784) (segMerge bt9_800 bt9_816)) (segMerge (segMerge bt9_832 bt9_848) (segMerge bt9_864 bt9_880)))
end A5.Interval.Seven

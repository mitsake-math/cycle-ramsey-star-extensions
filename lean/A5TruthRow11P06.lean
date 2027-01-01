import A5TruthData10
import A5TruthData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt11_768:Segment (truthCheck step 10 truth10 truth11) 768 784:=segChecked (a:=768) (c:=16) (by decide +kernel)
private theorem bt11_784:Segment (truthCheck step 10 truth10 truth11) 784 800:=segChecked (a:=784) (c:=16) (by decide +kernel)
private theorem bt11_800:Segment (truthCheck step 10 truth10 truth11) 800 816:=segChecked (a:=800) (c:=16) (by decide +kernel)
private theorem bt11_816:Segment (truthCheck step 10 truth10 truth11) 816 832:=segChecked (a:=816) (c:=16) (by decide +kernel)
private theorem bt11_832:Segment (truthCheck step 10 truth10 truth11) 832 848:=segChecked (a:=832) (c:=16) (by decide +kernel)
private theorem bt11_848:Segment (truthCheck step 10 truth10 truth11) 848 864:=segChecked (a:=848) (c:=16) (by decide +kernel)
private theorem bt11_864:Segment (truthCheck step 10 truth10 truth11) 864 880:=segChecked (a:=864) (c:=16) (by decide +kernel)
private theorem bt11_880:Segment (truthCheck step 10 truth10 truth11) 880 894:=segChecked (a:=880) (c:=14) (by decide +kernel)
theorem br11_768:Segment (truthCheck step 10 truth10 truth11) 768 894:=(segMerge (segMerge (segMerge bt11_768 bt11_784) (segMerge bt11_800 bt11_816)) (segMerge (segMerge bt11_832 bt11_848) (segMerge bt11_864 bt11_880)))
end A5.Interval.Seven

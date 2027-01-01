import A5TruthData06
import A5TruthData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt7_768:Segment (truthCheck step 6 truth6 truth7) 768 784:=segChecked (a:=768) (c:=16) (by decide +kernel)
private theorem bt7_784:Segment (truthCheck step 6 truth6 truth7) 784 800:=segChecked (a:=784) (c:=16) (by decide +kernel)
private theorem bt7_800:Segment (truthCheck step 6 truth6 truth7) 800 816:=segChecked (a:=800) (c:=16) (by decide +kernel)
private theorem bt7_816:Segment (truthCheck step 6 truth6 truth7) 816 832:=segChecked (a:=816) (c:=16) (by decide +kernel)
private theorem bt7_832:Segment (truthCheck step 6 truth6 truth7) 832 848:=segChecked (a:=832) (c:=16) (by decide +kernel)
private theorem bt7_848:Segment (truthCheck step 6 truth6 truth7) 848 864:=segChecked (a:=848) (c:=16) (by decide +kernel)
private theorem bt7_864:Segment (truthCheck step 6 truth6 truth7) 864 880:=segChecked (a:=864) (c:=16) (by decide +kernel)
private theorem bt7_880:Segment (truthCheck step 6 truth6 truth7) 880 896:=segChecked (a:=880) (c:=16) (by decide +kernel)
theorem br7_768:Segment (truthCheck step 6 truth6 truth7) 768 896:=(segMerge (segMerge (segMerge bt7_768 bt7_784) (segMerge bt7_800 bt7_816)) (segMerge (segMerge bt7_832 bt7_848) (segMerge bt7_864 bt7_880)))
end A5.Interval.Seven

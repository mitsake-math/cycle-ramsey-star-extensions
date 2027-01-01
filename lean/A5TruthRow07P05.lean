import A5TruthData06
import A5TruthData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt7_640:Segment (truthCheck step 6 truth6 truth7) 640 656:=segChecked (a:=640) (c:=16) (by decide +kernel)
private theorem bt7_656:Segment (truthCheck step 6 truth6 truth7) 656 672:=segChecked (a:=656) (c:=16) (by decide +kernel)
private theorem bt7_672:Segment (truthCheck step 6 truth6 truth7) 672 688:=segChecked (a:=672) (c:=16) (by decide +kernel)
private theorem bt7_688:Segment (truthCheck step 6 truth6 truth7) 688 704:=segChecked (a:=688) (c:=16) (by decide +kernel)
private theorem bt7_704:Segment (truthCheck step 6 truth6 truth7) 704 720:=segChecked (a:=704) (c:=16) (by decide +kernel)
private theorem bt7_720:Segment (truthCheck step 6 truth6 truth7) 720 736:=segChecked (a:=720) (c:=16) (by decide +kernel)
private theorem bt7_736:Segment (truthCheck step 6 truth6 truth7) 736 752:=segChecked (a:=736) (c:=16) (by decide +kernel)
private theorem bt7_752:Segment (truthCheck step 6 truth6 truth7) 752 768:=segChecked (a:=752) (c:=16) (by decide +kernel)
theorem br7_640:Segment (truthCheck step 6 truth6 truth7) 640 768:=(segMerge (segMerge (segMerge bt7_640 bt7_656) (segMerge bt7_672 bt7_688)) (segMerge (segMerge bt7_704 bt7_720) (segMerge bt7_736 bt7_752)))
end A5.Interval.Seven

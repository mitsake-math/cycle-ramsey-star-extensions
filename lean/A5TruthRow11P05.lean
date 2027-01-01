import A5TruthData10
import A5TruthData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt11_640:Segment (truthCheck step 10 truth10 truth11) 640 656:=segChecked (a:=640) (c:=16) (by decide +kernel)
private theorem bt11_656:Segment (truthCheck step 10 truth10 truth11) 656 672:=segChecked (a:=656) (c:=16) (by decide +kernel)
private theorem bt11_672:Segment (truthCheck step 10 truth10 truth11) 672 688:=segChecked (a:=672) (c:=16) (by decide +kernel)
private theorem bt11_688:Segment (truthCheck step 10 truth10 truth11) 688 704:=segChecked (a:=688) (c:=16) (by decide +kernel)
private theorem bt11_704:Segment (truthCheck step 10 truth10 truth11) 704 720:=segChecked (a:=704) (c:=16) (by decide +kernel)
private theorem bt11_720:Segment (truthCheck step 10 truth10 truth11) 720 736:=segChecked (a:=720) (c:=16) (by decide +kernel)
private theorem bt11_736:Segment (truthCheck step 10 truth10 truth11) 736 752:=segChecked (a:=736) (c:=16) (by decide +kernel)
private theorem bt11_752:Segment (truthCheck step 10 truth10 truth11) 752 768:=segChecked (a:=752) (c:=16) (by decide +kernel)
theorem br11_640:Segment (truthCheck step 10 truth10 truth11) 640 768:=(segMerge (segMerge (segMerge bt11_640 bt11_656) (segMerge bt11_672 bt11_688)) (segMerge (segMerge bt11_704 bt11_720) (segMerge bt11_736 bt11_752)))
end A5.Interval.Seven

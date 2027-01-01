import A5TruthData09
import A5TruthData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt10_640:Segment (truthCheck step 9 truth9 truth10) 640 656:=segChecked (a:=640) (c:=16) (by decide +kernel)
private theorem bt10_656:Segment (truthCheck step 9 truth9 truth10) 656 672:=segChecked (a:=656) (c:=16) (by decide +kernel)
private theorem bt10_672:Segment (truthCheck step 9 truth9 truth10) 672 688:=segChecked (a:=672) (c:=16) (by decide +kernel)
private theorem bt10_688:Segment (truthCheck step 9 truth9 truth10) 688 704:=segChecked (a:=688) (c:=16) (by decide +kernel)
private theorem bt10_704:Segment (truthCheck step 9 truth9 truth10) 704 720:=segChecked (a:=704) (c:=16) (by decide +kernel)
private theorem bt10_720:Segment (truthCheck step 9 truth9 truth10) 720 736:=segChecked (a:=720) (c:=16) (by decide +kernel)
private theorem bt10_736:Segment (truthCheck step 9 truth9 truth10) 736 745:=segChecked (a:=736) (c:=9) (by decide +kernel)
theorem br10_640:Segment (truthCheck step 9 truth9 truth10) 640 745:=(segMerge (segMerge bt10_640 (segMerge bt10_656 bt10_672)) (segMerge (segMerge bt10_688 bt10_704) (segMerge bt10_720 bt10_736)))
end A5.Interval.Seven

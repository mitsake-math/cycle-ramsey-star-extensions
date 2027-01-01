import A5TruthData08
import A5TruthData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt9_640:Segment (truthCheck step 8 truth8 truth9) 640 656:=segChecked (a:=640) (c:=16) (by decide +kernel)
private theorem bt9_656:Segment (truthCheck step 8 truth8 truth9) 656 672:=segChecked (a:=656) (c:=16) (by decide +kernel)
private theorem bt9_672:Segment (truthCheck step 8 truth8 truth9) 672 688:=segChecked (a:=672) (c:=16) (by decide +kernel)
private theorem bt9_688:Segment (truthCheck step 8 truth8 truth9) 688 704:=segChecked (a:=688) (c:=16) (by decide +kernel)
private theorem bt9_704:Segment (truthCheck step 8 truth8 truth9) 704 720:=segChecked (a:=704) (c:=16) (by decide +kernel)
private theorem bt9_720:Segment (truthCheck step 8 truth8 truth9) 720 736:=segChecked (a:=720) (c:=16) (by decide +kernel)
private theorem bt9_736:Segment (truthCheck step 8 truth8 truth9) 736 752:=segChecked (a:=736) (c:=16) (by decide +kernel)
private theorem bt9_752:Segment (truthCheck step 8 truth8 truth9) 752 768:=segChecked (a:=752) (c:=16) (by decide +kernel)
theorem br9_640:Segment (truthCheck step 8 truth8 truth9) 640 768:=(segMerge (segMerge (segMerge bt9_640 bt9_656) (segMerge bt9_672 bt9_688)) (segMerge (segMerge bt9_704 bt9_720) (segMerge bt9_736 bt9_752)))
end A5.Interval.Seven

import A5TruthData07
import A5TruthData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt8_640:Segment (truthCheck step 7 truth7 truth8) 640 656:=segChecked (a:=640) (c:=16) (by decide +kernel)
private theorem bt8_656:Segment (truthCheck step 7 truth7 truth8) 656 672:=segChecked (a:=656) (c:=16) (by decide +kernel)
private theorem bt8_672:Segment (truthCheck step 7 truth7 truth8) 672 688:=segChecked (a:=672) (c:=16) (by decide +kernel)
private theorem bt8_688:Segment (truthCheck step 7 truth7 truth8) 688 704:=segChecked (a:=688) (c:=16) (by decide +kernel)
private theorem bt8_704:Segment (truthCheck step 7 truth7 truth8) 704 720:=segChecked (a:=704) (c:=16) (by decide +kernel)
private theorem bt8_720:Segment (truthCheck step 7 truth7 truth8) 720 736:=segChecked (a:=720) (c:=16) (by decide +kernel)
private theorem bt8_736:Segment (truthCheck step 7 truth7 truth8) 736 752:=segChecked (a:=736) (c:=16) (by decide +kernel)
private theorem bt8_752:Segment (truthCheck step 7 truth7 truth8) 752 768:=segChecked (a:=752) (c:=16) (by decide +kernel)
theorem br8_640:Segment (truthCheck step 7 truth7 truth8) 640 768:=(segMerge (segMerge (segMerge bt8_640 bt8_656) (segMerge bt8_672 bt8_688)) (segMerge (segMerge bt8_704 bt8_720) (segMerge bt8_736 bt8_752)))
end A5.Interval.Seven

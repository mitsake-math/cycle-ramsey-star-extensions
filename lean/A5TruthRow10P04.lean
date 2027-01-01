import A5TruthData09
import A5TruthData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt10_512:Segment (truthCheck step 9 truth9 truth10) 512 528:=segChecked (a:=512) (c:=16) (by decide +kernel)
private theorem bt10_528:Segment (truthCheck step 9 truth9 truth10) 528 544:=segChecked (a:=528) (c:=16) (by decide +kernel)
private theorem bt10_544:Segment (truthCheck step 9 truth9 truth10) 544 560:=segChecked (a:=544) (c:=16) (by decide +kernel)
private theorem bt10_560:Segment (truthCheck step 9 truth9 truth10) 560 576:=segChecked (a:=560) (c:=16) (by decide +kernel)
private theorem bt10_576:Segment (truthCheck step 9 truth9 truth10) 576 592:=segChecked (a:=576) (c:=16) (by decide +kernel)
private theorem bt10_592:Segment (truthCheck step 9 truth9 truth10) 592 608:=segChecked (a:=592) (c:=16) (by decide +kernel)
private theorem bt10_608:Segment (truthCheck step 9 truth9 truth10) 608 624:=segChecked (a:=608) (c:=16) (by decide +kernel)
private theorem bt10_624:Segment (truthCheck step 9 truth9 truth10) 624 640:=segChecked (a:=624) (c:=16) (by decide +kernel)
theorem br10_512:Segment (truthCheck step 9 truth9 truth10) 512 640:=(segMerge (segMerge (segMerge bt10_512 bt10_528) (segMerge bt10_544 bt10_560)) (segMerge (segMerge bt10_576 bt10_592) (segMerge bt10_608 bt10_624)))
end A5.Interval.Seven

import A5TruthData10
import A5TruthData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt11_512:Segment (truthCheck step 10 truth10 truth11) 512 528:=segChecked (a:=512) (c:=16) (by decide +kernel)
private theorem bt11_528:Segment (truthCheck step 10 truth10 truth11) 528 544:=segChecked (a:=528) (c:=16) (by decide +kernel)
private theorem bt11_544:Segment (truthCheck step 10 truth10 truth11) 544 560:=segChecked (a:=544) (c:=16) (by decide +kernel)
private theorem bt11_560:Segment (truthCheck step 10 truth10 truth11) 560 576:=segChecked (a:=560) (c:=16) (by decide +kernel)
private theorem bt11_576:Segment (truthCheck step 10 truth10 truth11) 576 592:=segChecked (a:=576) (c:=16) (by decide +kernel)
private theorem bt11_592:Segment (truthCheck step 10 truth10 truth11) 592 608:=segChecked (a:=592) (c:=16) (by decide +kernel)
private theorem bt11_608:Segment (truthCheck step 10 truth10 truth11) 608 624:=segChecked (a:=608) (c:=16) (by decide +kernel)
private theorem bt11_624:Segment (truthCheck step 10 truth10 truth11) 624 640:=segChecked (a:=624) (c:=16) (by decide +kernel)
theorem br11_512:Segment (truthCheck step 10 truth10 truth11) 512 640:=(segMerge (segMerge (segMerge bt11_512 bt11_528) (segMerge bt11_544 bt11_560)) (segMerge (segMerge bt11_576 bt11_592) (segMerge bt11_608 bt11_624)))
end A5.Interval.Seven

import A5TruthData06
import A5TruthData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt7_512:Segment (truthCheck step 6 truth6 truth7) 512 528:=segChecked (a:=512) (c:=16) (by decide +kernel)
private theorem bt7_528:Segment (truthCheck step 6 truth6 truth7) 528 544:=segChecked (a:=528) (c:=16) (by decide +kernel)
private theorem bt7_544:Segment (truthCheck step 6 truth6 truth7) 544 560:=segChecked (a:=544) (c:=16) (by decide +kernel)
private theorem bt7_560:Segment (truthCheck step 6 truth6 truth7) 560 576:=segChecked (a:=560) (c:=16) (by decide +kernel)
private theorem bt7_576:Segment (truthCheck step 6 truth6 truth7) 576 592:=segChecked (a:=576) (c:=16) (by decide +kernel)
private theorem bt7_592:Segment (truthCheck step 6 truth6 truth7) 592 608:=segChecked (a:=592) (c:=16) (by decide +kernel)
private theorem bt7_608:Segment (truthCheck step 6 truth6 truth7) 608 624:=segChecked (a:=608) (c:=16) (by decide +kernel)
private theorem bt7_624:Segment (truthCheck step 6 truth6 truth7) 624 640:=segChecked (a:=624) (c:=16) (by decide +kernel)
theorem br7_512:Segment (truthCheck step 6 truth6 truth7) 512 640:=(segMerge (segMerge (segMerge bt7_512 bt7_528) (segMerge bt7_544 bt7_560)) (segMerge (segMerge bt7_576 bt7_592) (segMerge bt7_608 bt7_624)))
end A5.Interval.Seven

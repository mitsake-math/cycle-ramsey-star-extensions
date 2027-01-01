import A5TruthData07
import A5TruthData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt8_512:Segment (truthCheck step 7 truth7 truth8) 512 528:=segChecked (a:=512) (c:=16) (by decide +kernel)
private theorem bt8_528:Segment (truthCheck step 7 truth7 truth8) 528 544:=segChecked (a:=528) (c:=16) (by decide +kernel)
private theorem bt8_544:Segment (truthCheck step 7 truth7 truth8) 544 560:=segChecked (a:=544) (c:=16) (by decide +kernel)
private theorem bt8_560:Segment (truthCheck step 7 truth7 truth8) 560 576:=segChecked (a:=560) (c:=16) (by decide +kernel)
private theorem bt8_576:Segment (truthCheck step 7 truth7 truth8) 576 592:=segChecked (a:=576) (c:=16) (by decide +kernel)
private theorem bt8_592:Segment (truthCheck step 7 truth7 truth8) 592 608:=segChecked (a:=592) (c:=16) (by decide +kernel)
private theorem bt8_608:Segment (truthCheck step 7 truth7 truth8) 608 624:=segChecked (a:=608) (c:=16) (by decide +kernel)
private theorem bt8_624:Segment (truthCheck step 7 truth7 truth8) 624 640:=segChecked (a:=624) (c:=16) (by decide +kernel)
theorem br8_512:Segment (truthCheck step 7 truth7 truth8) 512 640:=(segMerge (segMerge (segMerge bt8_512 bt8_528) (segMerge bt8_544 bt8_560)) (segMerge (segMerge bt8_576 bt8_592) (segMerge bt8_608 bt8_624)))
end A5.Interval.Seven

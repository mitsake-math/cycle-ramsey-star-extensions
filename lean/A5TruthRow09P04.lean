import A5TruthData08
import A5TruthData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt9_512:Segment (truthCheck step 8 truth8 truth9) 512 528:=segChecked (a:=512) (c:=16) (by decide +kernel)
private theorem bt9_528:Segment (truthCheck step 8 truth8 truth9) 528 544:=segChecked (a:=528) (c:=16) (by decide +kernel)
private theorem bt9_544:Segment (truthCheck step 8 truth8 truth9) 544 560:=segChecked (a:=544) (c:=16) (by decide +kernel)
private theorem bt9_560:Segment (truthCheck step 8 truth8 truth9) 560 576:=segChecked (a:=560) (c:=16) (by decide +kernel)
private theorem bt9_576:Segment (truthCheck step 8 truth8 truth9) 576 592:=segChecked (a:=576) (c:=16) (by decide +kernel)
private theorem bt9_592:Segment (truthCheck step 8 truth8 truth9) 592 608:=segChecked (a:=592) (c:=16) (by decide +kernel)
private theorem bt9_608:Segment (truthCheck step 8 truth8 truth9) 608 624:=segChecked (a:=608) (c:=16) (by decide +kernel)
private theorem bt9_624:Segment (truthCheck step 8 truth8 truth9) 624 640:=segChecked (a:=624) (c:=16) (by decide +kernel)
theorem br9_512:Segment (truthCheck step 8 truth8 truth9) 512 640:=(segMerge (segMerge (segMerge bt9_512 bt9_528) (segMerge bt9_544 bt9_560)) (segMerge (segMerge bt9_576 bt9_592) (segMerge bt9_608 bt9_624)))
end A5.Interval.Seven

import A5TruthData08
import A5TruthData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt9_384:Segment (truthCheck step 8 truth8 truth9) 384 400:=segChecked (a:=384) (c:=16) (by decide +kernel)
private theorem bt9_400:Segment (truthCheck step 8 truth8 truth9) 400 416:=segChecked (a:=400) (c:=16) (by decide +kernel)
private theorem bt9_416:Segment (truthCheck step 8 truth8 truth9) 416 432:=segChecked (a:=416) (c:=16) (by decide +kernel)
private theorem bt9_432:Segment (truthCheck step 8 truth8 truth9) 432 448:=segChecked (a:=432) (c:=16) (by decide +kernel)
private theorem bt9_448:Segment (truthCheck step 8 truth8 truth9) 448 464:=segChecked (a:=448) (c:=16) (by decide +kernel)
private theorem bt9_464:Segment (truthCheck step 8 truth8 truth9) 464 480:=segChecked (a:=464) (c:=16) (by decide +kernel)
private theorem bt9_480:Segment (truthCheck step 8 truth8 truth9) 480 496:=segChecked (a:=480) (c:=16) (by decide +kernel)
private theorem bt9_496:Segment (truthCheck step 8 truth8 truth9) 496 512:=segChecked (a:=496) (c:=16) (by decide +kernel)
theorem br9_384:Segment (truthCheck step 8 truth8 truth9) 384 512:=(segMerge (segMerge (segMerge bt9_384 bt9_400) (segMerge bt9_416 bt9_432)) (segMerge (segMerge bt9_448 bt9_464) (segMerge bt9_480 bt9_496)))
end A5.Interval.Seven

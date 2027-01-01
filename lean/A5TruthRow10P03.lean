import A5TruthData09
import A5TruthData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt10_384:Segment (truthCheck step 9 truth9 truth10) 384 400:=segChecked (a:=384) (c:=16) (by decide +kernel)
private theorem bt10_400:Segment (truthCheck step 9 truth9 truth10) 400 416:=segChecked (a:=400) (c:=16) (by decide +kernel)
private theorem bt10_416:Segment (truthCheck step 9 truth9 truth10) 416 432:=segChecked (a:=416) (c:=16) (by decide +kernel)
private theorem bt10_432:Segment (truthCheck step 9 truth9 truth10) 432 448:=segChecked (a:=432) (c:=16) (by decide +kernel)
private theorem bt10_448:Segment (truthCheck step 9 truth9 truth10) 448 464:=segChecked (a:=448) (c:=16) (by decide +kernel)
private theorem bt10_464:Segment (truthCheck step 9 truth9 truth10) 464 480:=segChecked (a:=464) (c:=16) (by decide +kernel)
private theorem bt10_480:Segment (truthCheck step 9 truth9 truth10) 480 496:=segChecked (a:=480) (c:=16) (by decide +kernel)
private theorem bt10_496:Segment (truthCheck step 9 truth9 truth10) 496 512:=segChecked (a:=496) (c:=16) (by decide +kernel)
theorem br10_384:Segment (truthCheck step 9 truth9 truth10) 384 512:=(segMerge (segMerge (segMerge bt10_384 bt10_400) (segMerge bt10_416 bt10_432)) (segMerge (segMerge bt10_448 bt10_464) (segMerge bt10_480 bt10_496)))
end A5.Interval.Seven

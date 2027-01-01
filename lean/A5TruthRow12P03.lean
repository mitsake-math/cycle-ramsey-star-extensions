import A5TruthData11
import A5TruthData12
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt12_384:Segment (truthCheck step 11 truth11 truth12) 384 400:=segChecked (a:=384) (c:=16) (by decide +kernel)
private theorem bt12_400:Segment (truthCheck step 11 truth11 truth12) 400 416:=segChecked (a:=400) (c:=16) (by decide +kernel)
private theorem bt12_416:Segment (truthCheck step 11 truth11 truth12) 416 432:=segChecked (a:=416) (c:=16) (by decide +kernel)
private theorem bt12_432:Segment (truthCheck step 11 truth11 truth12) 432 448:=segChecked (a:=432) (c:=16) (by decide +kernel)
private theorem bt12_448:Segment (truthCheck step 11 truth11 truth12) 448 464:=segChecked (a:=448) (c:=16) (by decide +kernel)
private theorem bt12_464:Segment (truthCheck step 11 truth11 truth12) 464 480:=segChecked (a:=464) (c:=16) (by decide +kernel)
private theorem bt12_480:Segment (truthCheck step 11 truth11 truth12) 480 496:=segChecked (a:=480) (c:=16) (by decide +kernel)
private theorem bt12_496:Segment (truthCheck step 11 truth11 truth12) 496 506:=segChecked (a:=496) (c:=10) (by decide +kernel)
theorem br12_384:Segment (truthCheck step 11 truth11 truth12) 384 506:=(segMerge (segMerge (segMerge bt12_384 bt12_400) (segMerge bt12_416 bt12_432)) (segMerge (segMerge bt12_448 bt12_464) (segMerge bt12_480 bt12_496)))
end A5.Interval.Seven

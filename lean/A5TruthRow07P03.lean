import A5TruthData06
import A5TruthData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt7_384:Segment (truthCheck step 6 truth6 truth7) 384 400:=segChecked (a:=384) (c:=16) (by decide +kernel)
private theorem bt7_400:Segment (truthCheck step 6 truth6 truth7) 400 416:=segChecked (a:=400) (c:=16) (by decide +kernel)
private theorem bt7_416:Segment (truthCheck step 6 truth6 truth7) 416 432:=segChecked (a:=416) (c:=16) (by decide +kernel)
private theorem bt7_432:Segment (truthCheck step 6 truth6 truth7) 432 448:=segChecked (a:=432) (c:=16) (by decide +kernel)
private theorem bt7_448:Segment (truthCheck step 6 truth6 truth7) 448 464:=segChecked (a:=448) (c:=16) (by decide +kernel)
private theorem bt7_464:Segment (truthCheck step 6 truth6 truth7) 464 480:=segChecked (a:=464) (c:=16) (by decide +kernel)
private theorem bt7_480:Segment (truthCheck step 6 truth6 truth7) 480 496:=segChecked (a:=480) (c:=16) (by decide +kernel)
private theorem bt7_496:Segment (truthCheck step 6 truth6 truth7) 496 512:=segChecked (a:=496) (c:=16) (by decide +kernel)
theorem br7_384:Segment (truthCheck step 6 truth6 truth7) 384 512:=(segMerge (segMerge (segMerge bt7_384 bt7_400) (segMerge bt7_416 bt7_432)) (segMerge (segMerge bt7_448 bt7_464) (segMerge bt7_480 bt7_496)))
end A5.Interval.Seven

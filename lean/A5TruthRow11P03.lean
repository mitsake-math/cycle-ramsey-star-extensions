import A5TruthData10
import A5TruthData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt11_384:Segment (truthCheck step 10 truth10 truth11) 384 400:=segChecked (a:=384) (c:=16) (by decide +kernel)
private theorem bt11_400:Segment (truthCheck step 10 truth10 truth11) 400 416:=segChecked (a:=400) (c:=16) (by decide +kernel)
private theorem bt11_416:Segment (truthCheck step 10 truth10 truth11) 416 432:=segChecked (a:=416) (c:=16) (by decide +kernel)
private theorem bt11_432:Segment (truthCheck step 10 truth10 truth11) 432 448:=segChecked (a:=432) (c:=16) (by decide +kernel)
private theorem bt11_448:Segment (truthCheck step 10 truth10 truth11) 448 464:=segChecked (a:=448) (c:=16) (by decide +kernel)
private theorem bt11_464:Segment (truthCheck step 10 truth10 truth11) 464 480:=segChecked (a:=464) (c:=16) (by decide +kernel)
private theorem bt11_480:Segment (truthCheck step 10 truth10 truth11) 480 496:=segChecked (a:=480) (c:=16) (by decide +kernel)
private theorem bt11_496:Segment (truthCheck step 10 truth10 truth11) 496 512:=segChecked (a:=496) (c:=16) (by decide +kernel)
theorem br11_384:Segment (truthCheck step 10 truth10 truth11) 384 512:=(segMerge (segMerge (segMerge bt11_384 bt11_400) (segMerge bt11_416 bt11_432)) (segMerge (segMerge bt11_448 bt11_464) (segMerge bt11_480 bt11_496)))
end A5.Interval.Seven

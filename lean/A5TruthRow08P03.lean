import A5TruthData07
import A5TruthData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt8_384:Segment (truthCheck step 7 truth7 truth8) 384 400:=segChecked (a:=384) (c:=16) (by decide +kernel)
private theorem bt8_400:Segment (truthCheck step 7 truth7 truth8) 400 416:=segChecked (a:=400) (c:=16) (by decide +kernel)
private theorem bt8_416:Segment (truthCheck step 7 truth7 truth8) 416 432:=segChecked (a:=416) (c:=16) (by decide +kernel)
private theorem bt8_432:Segment (truthCheck step 7 truth7 truth8) 432 448:=segChecked (a:=432) (c:=16) (by decide +kernel)
private theorem bt8_448:Segment (truthCheck step 7 truth7 truth8) 448 464:=segChecked (a:=448) (c:=16) (by decide +kernel)
private theorem bt8_464:Segment (truthCheck step 7 truth7 truth8) 464 480:=segChecked (a:=464) (c:=16) (by decide +kernel)
private theorem bt8_480:Segment (truthCheck step 7 truth7 truth8) 480 496:=segChecked (a:=480) (c:=16) (by decide +kernel)
private theorem bt8_496:Segment (truthCheck step 7 truth7 truth8) 496 512:=segChecked (a:=496) (c:=16) (by decide +kernel)
theorem br8_384:Segment (truthCheck step 7 truth7 truth8) 384 512:=(segMerge (segMerge (segMerge bt8_384 bt8_400) (segMerge bt8_416 bt8_432)) (segMerge (segMerge bt8_448 bt8_464) (segMerge bt8_480 bt8_496)))
end A5.Interval.Seven

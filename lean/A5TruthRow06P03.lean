import A5TruthData05
import A5TruthData06
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt6_384:Segment (truthCheck step 5 truth5 truth6) 384 400:=segChecked (a:=384) (c:=16) (by decide +kernel)
private theorem bt6_400:Segment (truthCheck step 5 truth5 truth6) 400 416:=segChecked (a:=400) (c:=16) (by decide +kernel)
private theorem bt6_416:Segment (truthCheck step 5 truth5 truth6) 416 432:=segChecked (a:=416) (c:=16) (by decide +kernel)
private theorem bt6_432:Segment (truthCheck step 5 truth5 truth6) 432 448:=segChecked (a:=432) (c:=16) (by decide +kernel)
private theorem bt6_448:Segment (truthCheck step 5 truth5 truth6) 448 464:=segChecked (a:=448) (c:=16) (by decide +kernel)
private theorem bt6_464:Segment (truthCheck step 5 truth5 truth6) 464 480:=segChecked (a:=464) (c:=16) (by decide +kernel)
private theorem bt6_480:Segment (truthCheck step 5 truth5 truth6) 480 496:=segChecked (a:=480) (c:=16) (by decide +kernel)
private theorem bt6_496:Segment (truthCheck step 5 truth5 truth6) 496 502:=segChecked (a:=496) (c:=6) (by decide +kernel)
theorem br6_384:Segment (truthCheck step 5 truth5 truth6) 384 502:=(segMerge (segMerge (segMerge bt6_384 bt6_400) (segMerge bt6_416 bt6_432)) (segMerge (segMerge bt6_448 bt6_464) (segMerge bt6_480 bt6_496)))
end A5.Interval.Seven

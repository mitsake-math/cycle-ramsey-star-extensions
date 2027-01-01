import A5TruthData05
import A5TruthData06
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt6_256:Segment (truthCheck step 5 truth5 truth6) 256 272:=segChecked (a:=256) (c:=16) (by decide +kernel)
private theorem bt6_272:Segment (truthCheck step 5 truth5 truth6) 272 288:=segChecked (a:=272) (c:=16) (by decide +kernel)
private theorem bt6_288:Segment (truthCheck step 5 truth5 truth6) 288 304:=segChecked (a:=288) (c:=16) (by decide +kernel)
private theorem bt6_304:Segment (truthCheck step 5 truth5 truth6) 304 320:=segChecked (a:=304) (c:=16) (by decide +kernel)
private theorem bt6_320:Segment (truthCheck step 5 truth5 truth6) 320 336:=segChecked (a:=320) (c:=16) (by decide +kernel)
private theorem bt6_336:Segment (truthCheck step 5 truth5 truth6) 336 352:=segChecked (a:=336) (c:=16) (by decide +kernel)
private theorem bt6_352:Segment (truthCheck step 5 truth5 truth6) 352 368:=segChecked (a:=352) (c:=16) (by decide +kernel)
private theorem bt6_368:Segment (truthCheck step 5 truth5 truth6) 368 384:=segChecked (a:=368) (c:=16) (by decide +kernel)
theorem br6_256:Segment (truthCheck step 5 truth5 truth6) 256 384:=(segMerge (segMerge (segMerge bt6_256 bt6_272) (segMerge bt6_288 bt6_304)) (segMerge (segMerge bt6_320 bt6_336) (segMerge bt6_352 bt6_368)))
end A5.Interval.Seven

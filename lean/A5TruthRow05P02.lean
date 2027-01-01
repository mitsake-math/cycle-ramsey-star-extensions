import A5TruthData04
import A5TruthData05
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt5_256:Segment (truthCheck step 4 truth4 truth5) 256 272:=segChecked (a:=256) (c:=16) (by decide +kernel)
private theorem bt5_272:Segment (truthCheck step 4 truth4 truth5) 272 288:=segChecked (a:=272) (c:=16) (by decide +kernel)
private theorem bt5_288:Segment (truthCheck step 4 truth4 truth5) 288 304:=segChecked (a:=288) (c:=16) (by decide +kernel)
private theorem bt5_304:Segment (truthCheck step 4 truth4 truth5) 304 320:=segChecked (a:=304) (c:=16) (by decide +kernel)
private theorem bt5_320:Segment (truthCheck step 4 truth4 truth5) 320 336:=segChecked (a:=320) (c:=16) (by decide +kernel)
private theorem bt5_336:Segment (truthCheck step 4 truth4 truth5) 336 352:=segChecked (a:=336) (c:=16) (by decide +kernel)
private theorem bt5_352:Segment (truthCheck step 4 truth4 truth5) 352 368:=segChecked (a:=352) (c:=16) (by decide +kernel)
private theorem bt5_368:Segment (truthCheck step 4 truth4 truth5) 368 384:=segChecked (a:=368) (c:=16) (by decide +kernel)
theorem br5_256:Segment (truthCheck step 4 truth4 truth5) 256 384:=(segMerge (segMerge (segMerge bt5_256 bt5_272) (segMerge bt5_288 bt5_304)) (segMerge (segMerge bt5_320 bt5_336) (segMerge bt5_352 bt5_368)))
end A5.Interval.Seven

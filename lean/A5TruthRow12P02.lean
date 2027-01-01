import A5TruthData11
import A5TruthData12
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt12_256:Segment (truthCheck step 11 truth11 truth12) 256 272:=segChecked (a:=256) (c:=16) (by decide +kernel)
private theorem bt12_272:Segment (truthCheck step 11 truth11 truth12) 272 288:=segChecked (a:=272) (c:=16) (by decide +kernel)
private theorem bt12_288:Segment (truthCheck step 11 truth11 truth12) 288 304:=segChecked (a:=288) (c:=16) (by decide +kernel)
private theorem bt12_304:Segment (truthCheck step 11 truth11 truth12) 304 320:=segChecked (a:=304) (c:=16) (by decide +kernel)
private theorem bt12_320:Segment (truthCheck step 11 truth11 truth12) 320 336:=segChecked (a:=320) (c:=16) (by decide +kernel)
private theorem bt12_336:Segment (truthCheck step 11 truth11 truth12) 336 352:=segChecked (a:=336) (c:=16) (by decide +kernel)
private theorem bt12_352:Segment (truthCheck step 11 truth11 truth12) 352 368:=segChecked (a:=352) (c:=16) (by decide +kernel)
private theorem bt12_368:Segment (truthCheck step 11 truth11 truth12) 368 384:=segChecked (a:=368) (c:=16) (by decide +kernel)
theorem br12_256:Segment (truthCheck step 11 truth11 truth12) 256 384:=(segMerge (segMerge (segMerge bt12_256 bt12_272) (segMerge bt12_288 bt12_304)) (segMerge (segMerge bt12_320 bt12_336) (segMerge bt12_352 bt12_368)))
end A5.Interval.Seven

import A5TruthData09
import A5TruthData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt10_256:Segment (truthCheck step 9 truth9 truth10) 256 272:=segChecked (a:=256) (c:=16) (by decide +kernel)
private theorem bt10_272:Segment (truthCheck step 9 truth9 truth10) 272 288:=segChecked (a:=272) (c:=16) (by decide +kernel)
private theorem bt10_288:Segment (truthCheck step 9 truth9 truth10) 288 304:=segChecked (a:=288) (c:=16) (by decide +kernel)
private theorem bt10_304:Segment (truthCheck step 9 truth9 truth10) 304 320:=segChecked (a:=304) (c:=16) (by decide +kernel)
private theorem bt10_320:Segment (truthCheck step 9 truth9 truth10) 320 336:=segChecked (a:=320) (c:=16) (by decide +kernel)
private theorem bt10_336:Segment (truthCheck step 9 truth9 truth10) 336 352:=segChecked (a:=336) (c:=16) (by decide +kernel)
private theorem bt10_352:Segment (truthCheck step 9 truth9 truth10) 352 368:=segChecked (a:=352) (c:=16) (by decide +kernel)
private theorem bt10_368:Segment (truthCheck step 9 truth9 truth10) 368 384:=segChecked (a:=368) (c:=16) (by decide +kernel)
theorem br10_256:Segment (truthCheck step 9 truth9 truth10) 256 384:=(segMerge (segMerge (segMerge bt10_256 bt10_272) (segMerge bt10_288 bt10_304)) (segMerge (segMerge bt10_320 bt10_336) (segMerge bt10_352 bt10_368)))
end A5.Interval.Seven

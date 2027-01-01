import A5TruthData08
import A5TruthData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt9_256:Segment (truthCheck step 8 truth8 truth9) 256 272:=segChecked (a:=256) (c:=16) (by decide +kernel)
private theorem bt9_272:Segment (truthCheck step 8 truth8 truth9) 272 288:=segChecked (a:=272) (c:=16) (by decide +kernel)
private theorem bt9_288:Segment (truthCheck step 8 truth8 truth9) 288 304:=segChecked (a:=288) (c:=16) (by decide +kernel)
private theorem bt9_304:Segment (truthCheck step 8 truth8 truth9) 304 320:=segChecked (a:=304) (c:=16) (by decide +kernel)
private theorem bt9_320:Segment (truthCheck step 8 truth8 truth9) 320 336:=segChecked (a:=320) (c:=16) (by decide +kernel)
private theorem bt9_336:Segment (truthCheck step 8 truth8 truth9) 336 352:=segChecked (a:=336) (c:=16) (by decide +kernel)
private theorem bt9_352:Segment (truthCheck step 8 truth8 truth9) 352 368:=segChecked (a:=352) (c:=16) (by decide +kernel)
private theorem bt9_368:Segment (truthCheck step 8 truth8 truth9) 368 384:=segChecked (a:=368) (c:=16) (by decide +kernel)
theorem br9_256:Segment (truthCheck step 8 truth8 truth9) 256 384:=(segMerge (segMerge (segMerge bt9_256 bt9_272) (segMerge bt9_288 bt9_304)) (segMerge (segMerge bt9_320 bt9_336) (segMerge bt9_352 bt9_368)))
end A5.Interval.Seven

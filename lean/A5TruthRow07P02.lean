import A5TruthData06
import A5TruthData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt7_256:Segment (truthCheck step 6 truth6 truth7) 256 272:=segChecked (a:=256) (c:=16) (by decide +kernel)
private theorem bt7_272:Segment (truthCheck step 6 truth6 truth7) 272 288:=segChecked (a:=272) (c:=16) (by decide +kernel)
private theorem bt7_288:Segment (truthCheck step 6 truth6 truth7) 288 304:=segChecked (a:=288) (c:=16) (by decide +kernel)
private theorem bt7_304:Segment (truthCheck step 6 truth6 truth7) 304 320:=segChecked (a:=304) (c:=16) (by decide +kernel)
private theorem bt7_320:Segment (truthCheck step 6 truth6 truth7) 320 336:=segChecked (a:=320) (c:=16) (by decide +kernel)
private theorem bt7_336:Segment (truthCheck step 6 truth6 truth7) 336 352:=segChecked (a:=336) (c:=16) (by decide +kernel)
private theorem bt7_352:Segment (truthCheck step 6 truth6 truth7) 352 368:=segChecked (a:=352) (c:=16) (by decide +kernel)
private theorem bt7_368:Segment (truthCheck step 6 truth6 truth7) 368 384:=segChecked (a:=368) (c:=16) (by decide +kernel)
theorem br7_256:Segment (truthCheck step 6 truth6 truth7) 256 384:=(segMerge (segMerge (segMerge bt7_256 bt7_272) (segMerge bt7_288 bt7_304)) (segMerge (segMerge bt7_320 bt7_336) (segMerge bt7_352 bt7_368)))
end A5.Interval.Seven

import A5TruthData10
import A5TruthData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt11_256:Segment (truthCheck step 10 truth10 truth11) 256 272:=segChecked (a:=256) (c:=16) (by decide +kernel)
private theorem bt11_272:Segment (truthCheck step 10 truth10 truth11) 272 288:=segChecked (a:=272) (c:=16) (by decide +kernel)
private theorem bt11_288:Segment (truthCheck step 10 truth10 truth11) 288 304:=segChecked (a:=288) (c:=16) (by decide +kernel)
private theorem bt11_304:Segment (truthCheck step 10 truth10 truth11) 304 320:=segChecked (a:=304) (c:=16) (by decide +kernel)
private theorem bt11_320:Segment (truthCheck step 10 truth10 truth11) 320 336:=segChecked (a:=320) (c:=16) (by decide +kernel)
private theorem bt11_336:Segment (truthCheck step 10 truth10 truth11) 336 352:=segChecked (a:=336) (c:=16) (by decide +kernel)
private theorem bt11_352:Segment (truthCheck step 10 truth10 truth11) 352 368:=segChecked (a:=352) (c:=16) (by decide +kernel)
private theorem bt11_368:Segment (truthCheck step 10 truth10 truth11) 368 384:=segChecked (a:=368) (c:=16) (by decide +kernel)
theorem br11_256:Segment (truthCheck step 10 truth10 truth11) 256 384:=(segMerge (segMerge (segMerge bt11_256 bt11_272) (segMerge bt11_288 bt11_304)) (segMerge (segMerge bt11_320 bt11_336) (segMerge bt11_352 bt11_368)))
end A5.Interval.Seven

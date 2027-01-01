import A5TruthData07
import A5TruthData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bt8_256:Segment (truthCheck step 7 truth7 truth8) 256 272:=segChecked (a:=256) (c:=16) (by decide +kernel)
private theorem bt8_272:Segment (truthCheck step 7 truth7 truth8) 272 288:=segChecked (a:=272) (c:=16) (by decide +kernel)
private theorem bt8_288:Segment (truthCheck step 7 truth7 truth8) 288 304:=segChecked (a:=288) (c:=16) (by decide +kernel)
private theorem bt8_304:Segment (truthCheck step 7 truth7 truth8) 304 320:=segChecked (a:=304) (c:=16) (by decide +kernel)
private theorem bt8_320:Segment (truthCheck step 7 truth7 truth8) 320 336:=segChecked (a:=320) (c:=16) (by decide +kernel)
private theorem bt8_336:Segment (truthCheck step 7 truth7 truth8) 336 352:=segChecked (a:=336) (c:=16) (by decide +kernel)
private theorem bt8_352:Segment (truthCheck step 7 truth7 truth8) 352 368:=segChecked (a:=352) (c:=16) (by decide +kernel)
private theorem bt8_368:Segment (truthCheck step 7 truth7 truth8) 368 384:=segChecked (a:=368) (c:=16) (by decide +kernel)
theorem br8_256:Segment (truthCheck step 7 truth7 truth8) 256 384:=(segMerge (segMerge (segMerge bt8_256 bt8_272) (segMerge bt8_288 bt8_304)) (segMerge (segMerge bt8_320 bt8_336) (segMerge bt8_352 bt8_368)))
end A5.Interval.Seven

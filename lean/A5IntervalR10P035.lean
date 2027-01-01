import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p35b210:Segment (check step 9 lev9 lev10) 26880 27008:=segChecked (a:=26880) (c:=128) (by decide +kernel)
private theorem ch10p35b211:Segment (check step 9 lev9 lev10) 27008 27136:=segChecked (a:=27008) (c:=128) (by decide +kernel)
private theorem ch10p35b212:Segment (check step 9 lev9 lev10) 27136 27264:=segChecked (a:=27136) (c:=128) (by decide +kernel)
private theorem ch10p35b213:Segment (check step 9 lev9 lev10) 27264 27392:=segChecked (a:=27264) (c:=128) (by decide +kernel)
private theorem ch10p35b214:Segment (check step 9 lev9 lev10) 27392 27520:=segChecked (a:=27392) (c:=128) (by decide +kernel)
private theorem ch10p35b215:Segment (check step 9 lev9 lev10) 27520 27648:=segChecked (a:=27520) (c:=128) (by decide +kernel)
theorem ch10p35:Segment (check step 9 lev9 lev10) 26880 27648:=(segMerge (segMerge ch10p35b210 (segMerge ch10p35b211 ch10p35b212)) (segMerge ch10p35b213 (segMerge ch10p35b214 ch10p35b215)))
end A5.Interval.Seven

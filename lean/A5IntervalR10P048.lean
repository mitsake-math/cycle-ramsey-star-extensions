import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p48b288:Segment (check step 9 lev9 lev10) 36864 36992:=segChecked (a:=36864) (c:=128) (by decide +kernel)
private theorem ch10p48b289:Segment (check step 9 lev9 lev10) 36992 37120:=segChecked (a:=36992) (c:=128) (by decide +kernel)
private theorem ch10p48b290:Segment (check step 9 lev9 lev10) 37120 37248:=segChecked (a:=37120) (c:=128) (by decide +kernel)
private theorem ch10p48b291:Segment (check step 9 lev9 lev10) 37248 37376:=segChecked (a:=37248) (c:=128) (by decide +kernel)
private theorem ch10p48b292:Segment (check step 9 lev9 lev10) 37376 37504:=segChecked (a:=37376) (c:=128) (by decide +kernel)
private theorem ch10p48b293:Segment (check step 9 lev9 lev10) 37504 37632:=segChecked (a:=37504) (c:=128) (by decide +kernel)
theorem ch10p48:Segment (check step 9 lev9 lev10) 36864 37632:=(segMerge (segMerge ch10p48b288 (segMerge ch10p48b289 ch10p48b290)) (segMerge ch10p48b291 (segMerge ch10p48b292 ch10p48b293)))
end A5.Interval.Seven

import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p43b258:Segment (check step 6 lev6 lev7) 33024 33152:=segChecked (a:=33024) (c:=128) (by decide +kernel)
private theorem ch7p43b259:Segment (check step 6 lev6 lev7) 33152 33280:=segChecked (a:=33152) (c:=128) (by decide +kernel)
private theorem ch7p43b260:Segment (check step 6 lev6 lev7) 33280 33408:=segChecked (a:=33280) (c:=128) (by decide +kernel)
private theorem ch7p43b261:Segment (check step 6 lev6 lev7) 33408 33536:=segChecked (a:=33408) (c:=128) (by decide +kernel)
private theorem ch7p43b262:Segment (check step 6 lev6 lev7) 33536 33664:=segChecked (a:=33536) (c:=128) (by decide +kernel)
private theorem ch7p43b263:Segment (check step 6 lev6 lev7) 33664 33792:=segChecked (a:=33664) (c:=128) (by decide +kernel)
theorem ch7p43:Segment (check step 6 lev6 lev7) 33024 33792:=(segMerge (segMerge ch7p43b258 (segMerge ch7p43b259 ch7p43b260)) (segMerge ch7p43b261 (segMerge ch7p43b262 ch7p43b263)))
end A5.Interval.Seven

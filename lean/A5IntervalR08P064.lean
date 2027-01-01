import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p64b384:Segment (check step 7 lev7 lev8) 49152 49280:=segChecked (a:=49152) (c:=128) (by decide +kernel)
private theorem ch8p64b385:Segment (check step 7 lev7 lev8) 49280 49408:=segChecked (a:=49280) (c:=128) (by decide +kernel)
private theorem ch8p64b386:Segment (check step 7 lev7 lev8) 49408 49536:=segChecked (a:=49408) (c:=128) (by decide +kernel)
private theorem ch8p64b387:Segment (check step 7 lev7 lev8) 49536 49664:=segChecked (a:=49536) (c:=128) (by decide +kernel)
private theorem ch8p64b388:Segment (check step 7 lev7 lev8) 49664 49792:=segChecked (a:=49664) (c:=128) (by decide +kernel)
private theorem ch8p64b389:Segment (check step 7 lev7 lev8) 49792 49920:=segChecked (a:=49792) (c:=128) (by decide +kernel)
theorem ch8p64:Segment (check step 7 lev7 lev8) 49152 49920:=(segMerge (segMerge ch8p64b384 (segMerge ch8p64b385 ch8p64b386)) (segMerge ch8p64b387 (segMerge ch8p64b388 ch8p64b389)))
end A5.Interval.Seven

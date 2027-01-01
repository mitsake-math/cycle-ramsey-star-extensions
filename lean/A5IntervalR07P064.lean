import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p64b384:Segment (check step 6 lev6 lev7) 49152 49280:=segChecked (a:=49152) (c:=128) (by decide +kernel)
private theorem ch7p64b385:Segment (check step 6 lev6 lev7) 49280 49408:=segChecked (a:=49280) (c:=128) (by decide +kernel)
private theorem ch7p64b386:Segment (check step 6 lev6 lev7) 49408 49536:=segChecked (a:=49408) (c:=128) (by decide +kernel)
private theorem ch7p64b387:Segment (check step 6 lev6 lev7) 49536 49664:=segChecked (a:=49536) (c:=128) (by decide +kernel)
private theorem ch7p64b388:Segment (check step 6 lev6 lev7) 49664 49792:=segChecked (a:=49664) (c:=128) (by decide +kernel)
private theorem ch7p64b389:Segment (check step 6 lev6 lev7) 49792 49920:=segChecked (a:=49792) (c:=128) (by decide +kernel)
theorem ch7p64:Segment (check step 6 lev6 lev7) 49152 49920:=(segMerge (segMerge ch7p64b384 (segMerge ch7p64b385 ch7p64b386)) (segMerge ch7p64b387 (segMerge ch7p64b388 ch7p64b389)))
end A5.Interval.Seven

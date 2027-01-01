import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p44b264:Segment (check step 6 lev6 lev7) 33792 33920:=segChecked (a:=33792) (c:=128) (by decide +kernel)
private theorem ch7p44b265:Segment (check step 6 lev6 lev7) 33920 34048:=segChecked (a:=33920) (c:=128) (by decide +kernel)
private theorem ch7p44b266:Segment (check step 6 lev6 lev7) 34048 34176:=segChecked (a:=34048) (c:=128) (by decide +kernel)
private theorem ch7p44b267:Segment (check step 6 lev6 lev7) 34176 34304:=segChecked (a:=34176) (c:=128) (by decide +kernel)
private theorem ch7p44b268:Segment (check step 6 lev6 lev7) 34304 34432:=segChecked (a:=34304) (c:=128) (by decide +kernel)
private theorem ch7p44b269:Segment (check step 6 lev6 lev7) 34432 34560:=segChecked (a:=34432) (c:=128) (by decide +kernel)
theorem ch7p44:Segment (check step 6 lev6 lev7) 33792 34560:=(segMerge (segMerge ch7p44b264 (segMerge ch7p44b265 ch7p44b266)) (segMerge ch7p44b267 (segMerge ch7p44b268 ch7p44b269)))
end A5.Interval.Seven

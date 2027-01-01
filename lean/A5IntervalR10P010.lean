import A5IntervalData09
import A5IntervalData10
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch10p10b60:Segment (check step 9 lev9 lev10) 7680 7808:=segChecked (a:=7680) (c:=128) (by decide +kernel)
private theorem ch10p10b61:Segment (check step 9 lev9 lev10) 7808 7936:=segChecked (a:=7808) (c:=128) (by decide +kernel)
private theorem ch10p10b62:Segment (check step 9 lev9 lev10) 7936 8064:=segChecked (a:=7936) (c:=128) (by decide +kernel)
private theorem ch10p10b63:Segment (check step 9 lev9 lev10) 8064 8192:=segChecked (a:=8064) (c:=128) (by decide +kernel)
private theorem ch10p10b64:Segment (check step 9 lev9 lev10) 8192 8320:=segChecked (a:=8192) (c:=128) (by decide +kernel)
private theorem ch10p10b65:Segment (check step 9 lev9 lev10) 8320 8448:=segChecked (a:=8320) (c:=128) (by decide +kernel)
theorem ch10p10:Segment (check step 9 lev9 lev10) 7680 8448:=(segMerge (segMerge ch10p10b60 (segMerge ch10p10b61 ch10p10b62)) (segMerge ch10p10b63 (segMerge ch10p10b64 ch10p10b65)))
end A5.Interval.Seven

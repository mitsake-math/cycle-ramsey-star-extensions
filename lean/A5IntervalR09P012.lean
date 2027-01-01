import A5IntervalData08
import A5IntervalData09
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch9p12b72:Segment (check step 8 lev8 lev9) 9216 9344:=segChecked (a:=9216) (c:=128) (by decide +kernel)
private theorem ch9p12b73:Segment (check step 8 lev8 lev9) 9344 9472:=segChecked (a:=9344) (c:=128) (by decide +kernel)
private theorem ch9p12b74:Segment (check step 8 lev8 lev9) 9472 9600:=segChecked (a:=9472) (c:=128) (by decide +kernel)
private theorem ch9p12b75:Segment (check step 8 lev8 lev9) 9600 9728:=segChecked (a:=9600) (c:=128) (by decide +kernel)
private theorem ch9p12b76:Segment (check step 8 lev8 lev9) 9728 9856:=segChecked (a:=9728) (c:=128) (by decide +kernel)
private theorem ch9p12b77:Segment (check step 8 lev8 lev9) 9856 9984:=segChecked (a:=9856) (c:=128) (by decide +kernel)
theorem ch9p12:Segment (check step 8 lev8 lev9) 9216 9984:=(segMerge (segMerge ch9p12b72 (segMerge ch9p12b73 ch9p12b74)) (segMerge ch9p12b75 (segMerge ch9p12b76 ch9p12b77)))
end A5.Interval.Seven

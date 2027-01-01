import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p7b42:Segment (check step 6 lev6 lev7) 5376 5504:=segChecked (a:=5376) (c:=128) (by decide +kernel)
private theorem ch7p7b43:Segment (check step 6 lev6 lev7) 5504 5632:=segChecked (a:=5504) (c:=128) (by decide +kernel)
private theorem ch7p7b44:Segment (check step 6 lev6 lev7) 5632 5760:=segChecked (a:=5632) (c:=128) (by decide +kernel)
private theorem ch7p7b45:Segment (check step 6 lev6 lev7) 5760 5888:=segChecked (a:=5760) (c:=128) (by decide +kernel)
private theorem ch7p7b46:Segment (check step 6 lev6 lev7) 5888 6016:=segChecked (a:=5888) (c:=128) (by decide +kernel)
private theorem ch7p7b47:Segment (check step 6 lev6 lev7) 6016 6144:=segChecked (a:=6016) (c:=128) (by decide +kernel)
theorem ch7p7:Segment (check step 6 lev6 lev7) 5376 6144:=(segMerge (segMerge ch7p7b42 (segMerge ch7p7b43 ch7p7b44)) (segMerge ch7p7b45 (segMerge ch7p7b46 ch7p7b47)))
end A5.Interval.Seven

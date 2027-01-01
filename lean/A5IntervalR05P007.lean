import A5IntervalData04
import A5IntervalData05
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch5p7b42:Segment (check step 4 lev4 lev5) 5376 5504:=segChecked (a:=5376) (c:=128) (by decide +kernel)
private theorem ch5p7b43:Segment (check step 4 lev4 lev5) 5504 5632:=segChecked (a:=5504) (c:=128) (by decide +kernel)
private theorem ch5p7b44:Segment (check step 4 lev4 lev5) 5632 5760:=segChecked (a:=5632) (c:=128) (by decide +kernel)
private theorem ch5p7b45:Segment (check step 4 lev4 lev5) 5760 5888:=segChecked (a:=5760) (c:=128) (by decide +kernel)
private theorem ch5p7b46:Segment (check step 4 lev4 lev5) 5888 6016:=segChecked (a:=5888) (c:=128) (by decide +kernel)
private theorem ch5p7b47:Segment (check step 4 lev4 lev5) 6016 6144:=segChecked (a:=6016) (c:=128) (by decide +kernel)
theorem ch5p7:Segment (check step 4 lev4 lev5) 5376 6144:=(segMerge (segMerge ch5p7b42 (segMerge ch5p7b43 ch5p7b44)) (segMerge ch5p7b45 (segMerge ch5p7b46 ch5p7b47)))
end A5.Interval.Seven

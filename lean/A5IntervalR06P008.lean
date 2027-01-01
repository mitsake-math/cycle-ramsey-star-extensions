import A5IntervalData05
import A5IntervalData06
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch6p8b48:Segment (check step 5 lev5 lev6) 6144 6272:=segChecked (a:=6144) (c:=128) (by decide +kernel)
private theorem ch6p8b49:Segment (check step 5 lev5 lev6) 6272 6400:=segChecked (a:=6272) (c:=128) (by decide +kernel)
private theorem ch6p8b50:Segment (check step 5 lev5 lev6) 6400 6528:=segChecked (a:=6400) (c:=128) (by decide +kernel)
private theorem ch6p8b51:Segment (check step 5 lev5 lev6) 6528 6656:=segChecked (a:=6528) (c:=128) (by decide +kernel)
private theorem ch6p8b52:Segment (check step 5 lev5 lev6) 6656 6784:=segChecked (a:=6656) (c:=128) (by decide +kernel)
private theorem ch6p8b53:Segment (check step 5 lev5 lev6) 6784 6912:=segChecked (a:=6784) (c:=128) (by decide +kernel)
theorem ch6p8:Segment (check step 5 lev5 lev6) 6144 6912:=(segMerge (segMerge ch6p8b48 (segMerge ch6p8b49 ch6p8b50)) (segMerge ch6p8b51 (segMerge ch6p8b52 ch6p8b53)))
end A5.Interval.Seven

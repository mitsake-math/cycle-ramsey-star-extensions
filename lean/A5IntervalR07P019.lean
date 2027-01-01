import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p19b114:Segment (check step 6 lev6 lev7) 14592 14720:=segChecked (a:=14592) (c:=128) (by decide +kernel)
private theorem ch7p19b115:Segment (check step 6 lev6 lev7) 14720 14848:=segChecked (a:=14720) (c:=128) (by decide +kernel)
private theorem ch7p19b116:Segment (check step 6 lev6 lev7) 14848 14976:=segChecked (a:=14848) (c:=128) (by decide +kernel)
private theorem ch7p19b117:Segment (check step 6 lev6 lev7) 14976 15104:=segChecked (a:=14976) (c:=128) (by decide +kernel)
private theorem ch7p19b118:Segment (check step 6 lev6 lev7) 15104 15232:=segChecked (a:=15104) (c:=128) (by decide +kernel)
private theorem ch7p19b119:Segment (check step 6 lev6 lev7) 15232 15360:=segChecked (a:=15232) (c:=128) (by decide +kernel)
theorem ch7p19:Segment (check step 6 lev6 lev7) 14592 15360:=(segMerge (segMerge ch7p19b114 (segMerge ch7p19b115 ch7p19b116)) (segMerge ch7p19b117 (segMerge ch7p19b118 ch7p19b119)))
end A5.Interval.Seven

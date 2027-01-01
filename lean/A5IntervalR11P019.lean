import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p19b114:Segment (check step 10 lev10 lev11) 14592 14720:=segChecked (a:=14592) (c:=128) (by decide +kernel)
private theorem ch11p19b115:Segment (check step 10 lev10 lev11) 14720 14848:=segChecked (a:=14720) (c:=128) (by decide +kernel)
private theorem ch11p19b116:Segment (check step 10 lev10 lev11) 14848 14976:=segChecked (a:=14848) (c:=128) (by decide +kernel)
private theorem ch11p19b117:Segment (check step 10 lev10 lev11) 14976 15104:=segChecked (a:=14976) (c:=128) (by decide +kernel)
private theorem ch11p19b118:Segment (check step 10 lev10 lev11) 15104 15232:=segChecked (a:=15104) (c:=128) (by decide +kernel)
private theorem ch11p19b119:Segment (check step 10 lev10 lev11) 15232 15360:=segChecked (a:=15232) (c:=128) (by decide +kernel)
theorem ch11p19:Segment (check step 10 lev10 lev11) 14592 15360:=(segMerge (segMerge ch11p19b114 (segMerge ch11p19b115 ch11p19b116)) (segMerge ch11p19b117 (segMerge ch11p19b118 ch11p19b119)))
end A5.Interval.Seven

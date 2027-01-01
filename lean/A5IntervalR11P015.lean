import A5IntervalData10
import A5IntervalData11
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch11p15b90:Segment (check step 10 lev10 lev11) 11520 11648:=segChecked (a:=11520) (c:=128) (by decide +kernel)
private theorem ch11p15b91:Segment (check step 10 lev10 lev11) 11648 11776:=segChecked (a:=11648) (c:=128) (by decide +kernel)
private theorem ch11p15b92:Segment (check step 10 lev10 lev11) 11776 11904:=segChecked (a:=11776) (c:=128) (by decide +kernel)
private theorem ch11p15b93:Segment (check step 10 lev10 lev11) 11904 12032:=segChecked (a:=11904) (c:=128) (by decide +kernel)
private theorem ch11p15b94:Segment (check step 10 lev10 lev11) 12032 12160:=segChecked (a:=12032) (c:=128) (by decide +kernel)
private theorem ch11p15b95:Segment (check step 10 lev10 lev11) 12160 12288:=segChecked (a:=12160) (c:=128) (by decide +kernel)
theorem ch11p15:Segment (check step 10 lev10 lev11) 11520 12288:=(segMerge (segMerge ch11p15b90 (segMerge ch11p15b91 ch11p15b92)) (segMerge ch11p15b93 (segMerge ch11p15b94 ch11p15b95)))
end A5.Interval.Seven

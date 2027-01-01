import A5IntervalData05
import A5IntervalData06
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch6p15b90:Segment (check step 5 lev5 lev6) 11520 11648:=segChecked (a:=11520) (c:=128) (by decide +kernel)
private theorem ch6p15b91:Segment (check step 5 lev5 lev6) 11648 11776:=segChecked (a:=11648) (c:=128) (by decide +kernel)
private theorem ch6p15b92:Segment (check step 5 lev5 lev6) 11776 11904:=segChecked (a:=11776) (c:=128) (by decide +kernel)
private theorem ch6p15b93:Segment (check step 5 lev5 lev6) 11904 12032:=segChecked (a:=11904) (c:=128) (by decide +kernel)
private theorem ch6p15b94:Segment (check step 5 lev5 lev6) 12032 12160:=segChecked (a:=12032) (c:=128) (by decide +kernel)
private theorem ch6p15b95:Segment (check step 5 lev5 lev6) 12160 12259:=segChecked (a:=12160) (c:=99) (by decide +kernel)
theorem ch6p15:Segment (check step 5 lev5 lev6) 11520 12259:=(segMerge (segMerge ch6p15b90 (segMerge ch6p15b91 ch6p15b92)) (segMerge ch6p15b93 (segMerge ch6p15b94 ch6p15b95)))
end A5.Interval.Seven

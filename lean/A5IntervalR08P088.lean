import A5IntervalData07
import A5IntervalData08
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch8p88b528:Segment (check step 7 lev7 lev8) 67584 67712:=segChecked (a:=67584) (c:=128) (by decide +kernel)
private theorem ch8p88b529:Segment (check step 7 lev7 lev8) 67712 67840:=segChecked (a:=67712) (c:=128) (by decide +kernel)
private theorem ch8p88b530:Segment (check step 7 lev7 lev8) 67840 67968:=segChecked (a:=67840) (c:=128) (by decide +kernel)
private theorem ch8p88b531:Segment (check step 7 lev7 lev8) 67968 68096:=segChecked (a:=67968) (c:=128) (by decide +kernel)
private theorem ch8p88b532:Segment (check step 7 lev7 lev8) 68096 68224:=segChecked (a:=68096) (c:=128) (by decide +kernel)
private theorem ch8p88b533:Segment (check step 7 lev7 lev8) 68224 68352:=segChecked (a:=68224) (c:=128) (by decide +kernel)
theorem ch8p88:Segment (check step 7 lev7 lev8) 67584 68352:=(segMerge (segMerge ch8p88b528 (segMerge ch8p88b529 ch8p88b530)) (segMerge ch8p88b531 (segMerge ch8p88b532 ch8p88b533)))
end A5.Interval.Seven

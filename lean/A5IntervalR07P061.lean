import A5IntervalData06
import A5IntervalData07
namespace A5.Interval.Seven
open A5.Interval
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem ch7p61b366:Segment (check step 6 lev6 lev7) 46848 46976:=segChecked (a:=46848) (c:=128) (by decide +kernel)
private theorem ch7p61b367:Segment (check step 6 lev6 lev7) 46976 47104:=segChecked (a:=46976) (c:=128) (by decide +kernel)
private theorem ch7p61b368:Segment (check step 6 lev6 lev7) 47104 47232:=segChecked (a:=47104) (c:=128) (by decide +kernel)
private theorem ch7p61b369:Segment (check step 6 lev6 lev7) 47232 47360:=segChecked (a:=47232) (c:=128) (by decide +kernel)
private theorem ch7p61b370:Segment (check step 6 lev6 lev7) 47360 47488:=segChecked (a:=47360) (c:=128) (by decide +kernel)
private theorem ch7p61b371:Segment (check step 6 lev6 lev7) 47488 47616:=segChecked (a:=47488) (c:=128) (by decide +kernel)
theorem ch7p61:Segment (check step 6 lev6 lev7) 46848 47616:=(segMerge (segMerge ch7p61b366 (segMerge ch7p61b367 ch7p61b368)) (segMerge ch7p61b369 (segMerge ch7p61b370 ch7p61b371)))
end A5.Interval.Seven

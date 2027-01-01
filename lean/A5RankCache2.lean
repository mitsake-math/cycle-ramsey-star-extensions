import A5RankCache1
namespace A5.Components
open TCount
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem cOrd11x0:rankG 11 0=1:=by
  rw [rankGStep];change binom 10 0*ordinaryC 1*rankG 10 0+(0)=1;rw [cOrd10x0,cv1];try decide +kernel
theorem bOrd11x0:evalRank referenceB 11 0=1:=by
  rw [evalRankStep];change binom 10 0*referenceB 1*evalRank referenceB 10 0+(0)=1;rw [bOrd10x0];try decide +kernel
theorem cOrd11x1:rankG 11 1=55:=by
  rw [rankGStep];change binom 10 0*ordinaryC 1*rankG 10 1+(binom 10 1*ordinaryC 2*rankG 9 0+(0))=55;rw [cOrd10x1,cv1,cOrd9x0,cv2];try decide +kernel
theorem bOrd11x1:evalRank referenceB 11 1=0:=by
  rw [evalRankStep];change binom 10 0*referenceB 1*evalRank referenceB 10 1+(binom 10 1*referenceB 2*evalRank referenceB 9 0+(0))=0;rw [bOrd10x1,bOrd9x0];try decide +kernel
theorem cOrd11x2:rankG 11 2=1650:=by
  rw [rankGStep];change binom 10 0*ordinaryC 1*rankG 10 2+(binom 10 1*ordinaryC 2*rankG 9 1+(binom 10 2*ordinaryC 3*rankG 8 0+(0)))=1650;rw [cOrd10x2,cv1,cOrd9x1,cv2,cOrd8x0,cv3];try decide +kernel
theorem bOrd11x2:evalRank referenceB 11 2=165:=by
  rw [evalRankStep];change binom 10 0*referenceB 1*evalRank referenceB 10 2+(binom 10 1*referenceB 2*evalRank referenceB 9 1+(binom 10 2*referenceB 3*evalRank referenceB 8 0+(0)))=165;rw [bOrd10x2,bOrd9x1,bOrd8x0];try decide +kernel
theorem cOrd11x3:rankG 11 3=37950:=by
  rw [rankGStep];change binom 10 0*ordinaryC 1*rankG 10 3+(binom 10 1*ordinaryC 2*rankG 9 2+(binom 10 2*ordinaryC 3*rankG 8 1+(binom 10 3*ordinaryC 4*rankG 7 0+(0))))=37950;rw [cOrd10x3,cv1,cOrd9x2,cv2,cOrd8x1,cv3,cOrd7x0,cv4];try decide +kernel
theorem bOrd11x3:evalRank referenceB 11 3=3300:=by
  rw [evalRankStep];change binom 10 0*referenceB 1*evalRank referenceB 10 3+(binom 10 1*referenceB 2*evalRank referenceB 9 2+(binom 10 2*referenceB 3*evalRank referenceB 8 1+(binom 10 3*referenceB 4*evalRank referenceB 7 0+(0))))=3300;rw [bOrd10x3,bOrd9x2,bOrd8x1,bOrd7x0];try decide +kernel
theorem cOrd11x4:rankG 11 4=829521:=by
  rw [rankGStep];change binom 10 0*ordinaryC 1*rankG 10 4+(binom 10 1*ordinaryC 2*rankG 9 3+(binom 10 2*ordinaryC 3*rankG 8 2+(binom 10 3*ordinaryC 4*rankG 7 1+(binom 10 4*ordinaryC 5*rankG 6 0+(0)))))=829521;rw [cOrd10x4,cv1,cOrd9x3,cv2,cOrd8x2,cv3,cOrd7x1,cv4,cOrd6x0,cv5];try decide +kernel
theorem bOrd11x4:evalRank referenceB 11 4=121506:=by
  rw [evalRankStep];change binom 10 0*referenceB 1*evalRank referenceB 10 4+(binom 10 1*referenceB 2*evalRank referenceB 9 3+(binom 10 2*referenceB 3*evalRank referenceB 8 2+(binom 10 3*referenceB 4*evalRank referenceB 7 1+(binom 10 4*referenceB 5*evalRank referenceB 6 0+(0)))))=121506;rw [bOrd10x4,bOrd9x3,bOrd8x2,bOrd7x1,bOrd6x0];try decide +kernel
theorem cOrd11x5:rankG 11 5=21481383:=by
  rw [rankGStep];change binom 10 0*ordinaryC 1*rankG 10 5+(binom 10 1*ordinaryC 2*rankG 9 4+(binom 10 2*ordinaryC 3*rankG 8 3+(binom 10 3*ordinaryC 4*rankG 7 2+(binom 10 4*ordinaryC 5*rankG 6 1+(binom 10 5*ordinaryC 6*rankG 5 0+(0))))))=21481383;rw [cOrd10x5,cv1,cOrd9x4,cv2,cOrd8x3,cv3,cOrd7x2,cv4,cOrd6x1,cv5,cOrd5x0,cv6];try decide +kernel
theorem bOrd11x5:evalRank referenceB 11 5=5644716:=by
  rw [evalRankStep];change binom 10 0*referenceB 1*evalRank referenceB 10 5+(binom 10 1*referenceB 2*evalRank referenceB 9 4+(binom 10 2*referenceB 3*evalRank referenceB 8 3+(binom 10 3*referenceB 4*evalRank referenceB 7 2+(binom 10 4*referenceB 5*evalRank referenceB 6 1+(binom 10 5*referenceB 6*evalRank referenceB 5 0+(0))))))=5644716;rw [bOrd10x5,bOrd9x4,bOrd8x3,bOrd7x2,bOrd6x1,bOrd5x0];try decide +kernel
theorem cOrd12x0:rankG 12 0=1:=by
  rw [rankGStep];change binom 11 0*ordinaryC 1*rankG 11 0+(0)=1;rw [cOrd11x0,cv1];try decide +kernel
theorem bOrd12x0:evalRank referenceB 12 0=1:=by
  rw [evalRankStep];change binom 11 0*referenceB 1*evalRank referenceB 11 0+(0)=1;rw [bOrd11x0];try decide +kernel
theorem cOrd12x1:rankG 12 1=66:=by
  rw [rankGStep];change binom 11 0*ordinaryC 1*rankG 11 1+(binom 11 1*ordinaryC 2*rankG 10 0+(0))=66;rw [cOrd11x1,cv1,cOrd10x0,cv2];try decide +kernel
theorem bOrd12x1:evalRank referenceB 12 1=0:=by
  rw [evalRankStep];change binom 11 0*referenceB 1*evalRank referenceB 11 1+(binom 11 1*referenceB 2*evalRank referenceB 10 0+(0))=0;rw [bOrd11x1,bOrd10x0];try decide +kernel
theorem cOrd12x2:rankG 12 2=2365:=by
  rw [rankGStep];change binom 11 0*ordinaryC 1*rankG 11 2+(binom 11 1*ordinaryC 2*rankG 10 1+(binom 11 2*ordinaryC 3*rankG 9 0+(0)))=2365;rw [cOrd11x2,cv1,cOrd10x1,cv2,cOrd9x0,cv3];try decide +kernel
theorem bOrd12x2:evalRank referenceB 12 2=220:=by
  rw [evalRankStep];change binom 11 0*referenceB 1*evalRank referenceB 11 2+(binom 11 1*referenceB 2*evalRank referenceB 10 1+(binom 11 2*referenceB 3*evalRank referenceB 9 0+(0)))=220;rw [bOrd11x2,bOrd10x1,bOrd9x0];try decide +kernel
theorem cOrd12x3:rankG 12 3=64350:=by
  rw [rankGStep];change binom 11 0*ordinaryC 1*rankG 11 3+(binom 11 1*ordinaryC 2*rankG 10 2+(binom 11 2*ordinaryC 3*rankG 9 1+(binom 11 3*ordinaryC 4*rankG 8 0+(0))))=64350;rw [cOrd11x3,cv1,cOrd10x2,cv2,cOrd9x1,cv3,cOrd8x0,cv4];try decide +kernel
theorem bOrd12x3:evalRank referenceB 12 3=4950:=by
  rw [evalRankStep];change binom 11 0*referenceB 1*evalRank referenceB 11 3+(binom 11 1*referenceB 2*evalRank referenceB 10 2+(binom 11 2*referenceB 3*evalRank referenceB 9 1+(binom 11 3*referenceB 4*evalRank referenceB 8 0+(0))))=4950;rw [bOrd11x3,bOrd10x2,bOrd9x1,bOrd8x0];try decide +kernel
theorem cOrd12x4:rankG 12 4=1635711:=by
  rw [rankGStep];change binom 11 0*ordinaryC 1*rankG 11 4+(binom 11 1*ordinaryC 2*rankG 10 3+(binom 11 2*ordinaryC 3*rankG 9 2+(binom 11 3*ordinaryC 4*rankG 8 1+(binom 11 4*ordinaryC 5*rankG 7 0+(0)))))=1635711;rw [cOrd11x4,cv1,cOrd10x3,cv2,cOrd9x2,cv3,cOrd8x1,cv4,cOrd7x0,cv5];try decide +kernel
theorem bOrd12x4:evalRank referenceB 12 4=209616:=by
  rw [evalRankStep];change binom 11 0*referenceB 1*evalRank referenceB 11 4+(binom 11 1*referenceB 2*evalRank referenceB 10 3+(binom 11 2*referenceB 3*evalRank referenceB 9 2+(binom 11 3*referenceB 4*evalRank referenceB 8 1+(binom 11 4*referenceB 5*evalRank referenceB 7 0+(0)))))=209616;rw [bOrd11x4,bOrd10x3,bOrd9x2,bOrd8x1,bOrd7x0];try decide +kernel
theorem cOrd12x5:rankG 12 5=48334902:=by
  rw [rankGStep];change binom 11 0*ordinaryC 1*rankG 11 5+(binom 11 1*ordinaryC 2*rankG 10 4+(binom 11 2*ordinaryC 3*rankG 9 3+(binom 11 3*ordinaryC 4*rankG 8 2+(binom 11 4*ordinaryC 5*rankG 7 1+(binom 11 5*ordinaryC 6*rankG 6 0+(0))))))=48334902;rw [cOrd11x5,cv1,cOrd10x4,cv2,cOrd9x3,cv3,cOrd8x2,cv4,cOrd7x1,cv5,cOrd6x0,cv6];try decide +kernel
theorem bOrd12x5:evalRank referenceB 12 5=11335632:=by
  rw [evalRankStep];change binom 11 0*referenceB 1*evalRank referenceB 11 5+(binom 11 1*referenceB 2*evalRank referenceB 10 4+(binom 11 2*referenceB 3*evalRank referenceB 9 3+(binom 11 3*referenceB 4*evalRank referenceB 8 2+(binom 11 4*referenceB 5*evalRank referenceB 7 1+(binom 11 5*referenceB 6*evalRank referenceB 6 0+(0))))))=11335632;rw [bOrd11x5,bOrd10x4,bOrd9x3,bOrd8x2,bOrd7x1,bOrd6x0];try decide +kernel
theorem cOrd13x0:rankG 13 0=1:=by
  rw [rankGStep];change binom 12 0*ordinaryC 1*rankG 12 0+(0)=1;rw [cOrd12x0,cv1];try decide +kernel
theorem bOrd13x0:evalRank referenceB 13 0=1:=by
  rw [evalRankStep];change binom 12 0*referenceB 1*evalRank referenceB 12 0+(0)=1;rw [bOrd12x0];try decide +kernel
theorem cOrd13x1:rankG 13 1=78:=by
  rw [rankGStep];change binom 12 0*ordinaryC 1*rankG 12 1+(binom 12 1*ordinaryC 2*rankG 11 0+(0))=78;rw [cOrd12x1,cv1,cOrd11x0,cv2];try decide +kernel
theorem bOrd13x1:evalRank referenceB 13 1=0:=by
  rw [evalRankStep];change binom 12 0*referenceB 1*evalRank referenceB 12 1+(binom 12 1*referenceB 2*evalRank referenceB 11 0+(0))=0;rw [bOrd12x1,bOrd11x0];try decide +kernel
theorem cOrd13x2:rankG 13 2=3289:=by
  rw [rankGStep];change binom 12 0*ordinaryC 1*rankG 12 2+(binom 12 1*ordinaryC 2*rankG 11 1+(binom 12 2*ordinaryC 3*rankG 10 0+(0)))=3289;rw [cOrd12x2,cv1,cOrd11x1,cv2,cOrd10x0,cv3];try decide +kernel
theorem bOrd13x2:evalRank referenceB 13 2=286:=by
  rw [evalRankStep];change binom 12 0*referenceB 1*evalRank referenceB 12 2+(binom 12 1*referenceB 2*evalRank referenceB 11 1+(binom 12 2*referenceB 3*evalRank referenceB 10 0+(0)))=286;rw [bOrd12x2,bOrd11x1,bOrd10x0];try decide +kernel
theorem cOrd13x3:rankG 13 3=104390:=by
  rw [rankGStep];change binom 12 0*ordinaryC 1*rankG 12 3+(binom 12 1*ordinaryC 2*rankG 11 2+(binom 12 2*ordinaryC 3*rankG 10 1+(binom 12 3*ordinaryC 4*rankG 9 0+(0))))=104390;rw [cOrd12x3,cv1,cOrd11x2,cv2,cOrd10x1,cv3,cOrd9x0,cv4];try decide +kernel
theorem bOrd13x3:evalRank referenceB 13 3=7150:=by
  rw [evalRankStep];change binom 12 0*referenceB 1*evalRank referenceB 12 3+(binom 12 1*referenceB 2*evalRank referenceB 11 2+(binom 12 2*referenceB 3*evalRank referenceB 10 1+(binom 12 3*referenceB 4*evalRank referenceB 9 0+(0))))=7150;rw [bOrd12x3,bOrd11x2,bOrd10x1,bOrd9x0];try decide +kernel
theorem cOrd13x4:rankG 13 4=3045471:=by
  rw [rankGStep];change binom 12 0*ordinaryC 1*rankG 12 4+(binom 12 1*ordinaryC 2*rankG 11 3+(binom 12 2*ordinaryC 3*rankG 10 2+(binom 12 3*ordinaryC 4*rankG 9 1+(binom 12 4*ordinaryC 5*rankG 8 0+(0)))))=3045471;rw [cOrd12x4,cv1,cOrd11x3,cv2,cOrd10x2,cv3,cOrd9x1,cv4,cOrd8x0,cv5];try decide +kernel
theorem bOrd13x4:evalRank referenceB 13 4=342771:=by
  rw [evalRankStep];change binom 12 0*referenceB 1*evalRank referenceB 12 4+(binom 12 1*referenceB 2*evalRank referenceB 11 3+(binom 12 2*referenceB 3*evalRank referenceB 10 2+(binom 12 3*referenceB 4*evalRank referenceB 9 1+(binom 12 4*referenceB 5*evalRank referenceB 8 0+(0)))))=342771;rw [bOrd12x4,bOrd11x3,bOrd10x2,bOrd9x1,bOrd8x0];try decide +kernel
theorem cOrd13x5:rankG 13 5=101097282:=by
  rw [rankGStep];change binom 12 0*ordinaryC 1*rankG 12 5+(binom 12 1*ordinaryC 2*rankG 11 4+(binom 12 2*ordinaryC 3*rankG 10 3+(binom 12 3*ordinaryC 4*rankG 9 2+(binom 12 4*ordinaryC 5*rankG 8 1+(binom 12 5*ordinaryC 6*rankG 7 0+(0))))))=101097282;rw [cOrd12x5,cv1,cOrd11x4,cv2,cOrd10x3,cv3,cOrd9x2,cv4,cOrd8x1,cv5,cOrd7x0,cv6];try decide +kernel
theorem bOrd13x5:evalRank referenceB 13 5=21137688:=by
  rw [evalRankStep];change binom 12 0*referenceB 1*evalRank referenceB 12 5+(binom 12 1*referenceB 2*evalRank referenceB 11 4+(binom 12 2*referenceB 3*evalRank referenceB 10 3+(binom 12 3*referenceB 4*evalRank referenceB 9 2+(binom 12 4*referenceB 5*evalRank referenceB 8 1+(binom 12 5*referenceB 6*evalRank referenceB 7 0+(0))))))=21137688;rw [bOrd12x5,bOrd11x4,bOrd10x3,bOrd9x2,bOrd8x1,bOrd7x0];try decide +kernel
theorem cOrd14x0:rankG 14 0=1:=by
  rw [rankGStep];change binom 13 0*ordinaryC 1*rankG 13 0+(0)=1;rw [cOrd13x0,cv1];try decide +kernel
theorem bOrd14x0:evalRank referenceB 14 0=1:=by
  rw [evalRankStep];change binom 13 0*referenceB 1*evalRank referenceB 13 0+(0)=1;rw [bOrd13x0];try decide +kernel
theorem cOrd14x1:rankG 14 1=91:=by
  rw [rankGStep];change binom 13 0*ordinaryC 1*rankG 13 1+(binom 13 1*ordinaryC 2*rankG 12 0+(0))=91;rw [cOrd13x1,cv1,cOrd12x0,cv2];try decide +kernel
theorem bOrd14x1:evalRank referenceB 14 1=0:=by
  rw [evalRankStep];change binom 13 0*referenceB 1*evalRank referenceB 13 1+(binom 13 1*referenceB 2*evalRank referenceB 12 0+(0))=0;rw [bOrd13x1,bOrd12x0];try decide +kernel
theorem cOrd14x2:rankG 14 2=4459:=by
  rw [rankGStep];change binom 13 0*ordinaryC 1*rankG 13 2+(binom 13 1*ordinaryC 2*rankG 12 1+(binom 13 2*ordinaryC 3*rankG 11 0+(0)))=4459;rw [cOrd13x2,cv1,cOrd12x1,cv2,cOrd11x0,cv3];try decide +kernel
theorem bOrd14x2:evalRank referenceB 14 2=364:=by
  rw [evalRankStep];change binom 13 0*referenceB 1*evalRank referenceB 13 2+(binom 13 1*referenceB 2*evalRank referenceB 12 1+(binom 13 2*referenceB 3*evalRank referenceB 11 0+(0)))=364;rw [bOrd13x2,bOrd12x1,bOrd11x0];try decide +kernel
theorem cOrd14x3:rankG 14 3=163163:=by
  rw [rankGStep];change binom 13 0*ordinaryC 1*rankG 13 3+(binom 13 1*ordinaryC 2*rankG 12 2+(binom 13 2*ordinaryC 3*rankG 11 1+(binom 13 3*ordinaryC 4*rankG 10 0+(0))))=163163;rw [cOrd13x3,cv1,cOrd12x2,cv2,cOrd11x1,cv3,cOrd10x0,cv4];try decide +kernel
theorem bOrd14x3:evalRank referenceB 14 3=10010:=by
  rw [evalRankStep];change binom 13 0*referenceB 1*evalRank referenceB 13 3+(binom 13 1*referenceB 2*evalRank referenceB 12 2+(binom 13 2*referenceB 3*evalRank referenceB 11 1+(binom 13 3*referenceB 4*evalRank referenceB 10 0+(0))))=10010;rw [bOrd13x3,bOrd12x2,bOrd11x1,bOrd10x0];try decide +kernel
theorem cOrd14x4:rankG 14 4=5406401:=by
  rw [rankGStep];change binom 13 0*ordinaryC 1*rankG 13 4+(binom 13 1*ordinaryC 2*rankG 12 3+(binom 13 2*ordinaryC 3*rankG 11 2+(binom 13 3*ordinaryC 4*rankG 10 1+(binom 13 4*ordinaryC 5*rankG 9 0+(0)))))=5406401;rw [cOrd13x4,cv1,cOrd12x3,cv2,cOrd11x2,cv3,cOrd10x1,cv4,cOrd9x0,cv5];try decide +kernel
theorem bOrd14x4:evalRank referenceB 14 4=536536:=by
  rw [evalRankStep];change binom 13 0*referenceB 1*evalRank referenceB 13 4+(binom 13 1*referenceB 2*evalRank referenceB 12 3+(binom 13 2*referenceB 3*evalRank referenceB 11 2+(binom 13 3*referenceB 4*evalRank referenceB 10 1+(binom 13 4*referenceB 5*evalRank referenceB 9 0+(0)))))=536536;rw [bOrd13x4,bOrd12x3,bOrd11x2,bOrd10x1,bOrd9x0];try decide +kernel
theorem cOrd14x5:rankG 14 5=199372173:=by
  rw [rankGStep];change binom 13 0*ordinaryC 1*rankG 13 5+(binom 13 1*ordinaryC 2*rankG 12 4+(binom 13 2*ordinaryC 3*rankG 11 3+(binom 13 3*ordinaryC 4*rankG 10 2+(binom 13 4*ordinaryC 5*rankG 9 1+(binom 13 5*ordinaryC 6*rankG 8 0+(0))))))=199372173;rw [cOrd13x5,cv1,cOrd12x4,cv2,cOrd11x3,cv3,cOrd10x2,cv4,cOrd9x1,cv5,cOrd8x0,cv6];try decide +kernel
theorem bOrd14x5:evalRank referenceB 14 5=37141104:=by
  rw [evalRankStep];change binom 13 0*referenceB 1*evalRank referenceB 13 5+(binom 13 1*referenceB 2*evalRank referenceB 12 4+(binom 13 2*referenceB 3*evalRank referenceB 11 3+(binom 13 3*referenceB 4*evalRank referenceB 10 2+(binom 13 4*referenceB 5*evalRank referenceB 9 1+(binom 13 5*referenceB 6*evalRank referenceB 8 0+(0))))))=37141104;rw [bOrd13x5,bOrd12x4,bOrd11x3,bOrd10x2,bOrd9x1,bOrd8x0];try decide +kernel
end A5.Components

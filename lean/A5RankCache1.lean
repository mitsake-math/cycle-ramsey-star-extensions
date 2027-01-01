import A5RankCache0
namespace A5.Components
open TCount
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem cOrd6x0:rankG 6 0=1:=by
  rw [rankGStep];change binom 5 0*ordinaryC 1*rankG 5 0+(0)=1;rw [cOrd5x0,cv1];try decide +kernel
theorem bOrd6x0:evalRank referenceB 6 0=1:=by
  rw [evalRankStep];change binom 5 0*referenceB 1*evalRank referenceB 5 0+(0)=1;rw [bOrd5x0];try decide +kernel
theorem cOrd6x1:rankG 6 1=15:=by
  rw [rankGStep];change binom 5 0*ordinaryC 1*rankG 5 1+(binom 5 1*ordinaryC 2*rankG 4 0+(0))=15;rw [cOrd5x1,cv1,cOrd4x0,cv2];try decide +kernel
theorem bOrd6x1:evalRank referenceB 6 1=0:=by
  rw [evalRankStep];change binom 5 0*referenceB 1*evalRank referenceB 5 1+(binom 5 1*referenceB 2*evalRank referenceB 4 0+(0))=0;rw [bOrd5x1,bOrd4x0];try decide +kernel
theorem cOrd6x2:rankG 6 2=125:=by
  rw [rankGStep];change binom 5 0*ordinaryC 1*rankG 5 2+(binom 5 1*ordinaryC 2*rankG 4 1+(binom 5 2*ordinaryC 3*rankG 3 0+(0)))=125;rw [cOrd5x2,cv1,cOrd4x1,cv2,cOrd3x0,cv3];try decide +kernel
theorem bOrd6x2:evalRank referenceB 6 2=20:=by
  rw [evalRankStep];change binom 5 0*referenceB 1*evalRank referenceB 5 2+(binom 5 1*referenceB 2*evalRank referenceB 4 1+(binom 5 2*referenceB 3*evalRank referenceB 3 0+(0)))=20;rw [bOrd5x2,bOrd4x1,bOrd3x0];try decide +kernel
theorem cOrd6x3:rankG 6 3=825:=by
  rw [rankGStep];change binom 5 0*ordinaryC 1*rankG 5 3+(binom 5 1*ordinaryC 2*rankG 4 2+(binom 5 2*ordinaryC 3*rankG 3 1+(binom 5 3*ordinaryC 4*rankG 2 0+(0))))=825;rw [cOrd5x3,cv1,cOrd4x2,cv2,cOrd3x1,cv3,cOrd2x0,cv4];try decide +kernel
theorem bOrd6x3:evalRank referenceB 6 3=150:=by
  rw [evalRankStep];change binom 5 0*referenceB 1*evalRank referenceB 5 3+(binom 5 1*referenceB 2*evalRank referenceB 4 2+(binom 5 2*referenceB 3*evalRank referenceB 3 1+(binom 5 3*referenceB 4*evalRank referenceB 2 0+(0))))=150;rw [bOrd5x3,bOrd4x2,bOrd3x1,bOrd2x0];try decide +kernel
theorem cOrd6x4:rankG 6 4=5098:=by
  rw [rankGStep];change binom 5 0*ordinaryC 1*rankG 5 4+(binom 5 1*ordinaryC 2*rankG 4 3+(binom 5 2*ordinaryC 3*rankG 3 2+(binom 5 3*ordinaryC 4*rankG 2 1+(binom 5 4*ordinaryC 5*rankG 1 0+(0)))))=5098;rw [cOrd5x4,cv1,cOrd4x3,cv2,cOrd3x2,cv3,cOrd2x1,cv4,cOrd1x0,cv5];try decide +kernel
theorem bOrd6x4:evalRank referenceB 6 4=1528:=by
  rw [evalRankStep];change binom 5 0*referenceB 1*evalRank referenceB 5 4+(binom 5 1*referenceB 2*evalRank referenceB 4 3+(binom 5 2*referenceB 3*evalRank referenceB 3 2+(binom 5 3*referenceB 4*evalRank referenceB 2 1+(binom 5 4*referenceB 5*evalRank referenceB 1 0+(0)))))=1528;rw [bOrd5x4,bOrd4x3,bOrd3x2,bOrd2x1,bOrd1x0];try decide +kernel
theorem cOrd6x5:rankG 6 5=26704:=by
  rw [rankGStep];change binom 5 0*ordinaryC 1*rankG 5 5+(binom 5 1*ordinaryC 2*rankG 4 4+(binom 5 2*ordinaryC 3*rankG 3 3+(binom 5 3*ordinaryC 4*rankG 2 2+(binom 5 4*ordinaryC 5*rankG 1 1+(binom 5 5*ordinaryC 6*rankG 0 0+(0))))))=26704;rw [cOrd5x5,cv1,cOrd4x4,cv2,cOrd3x3,cv3,cOrd2x2,cv4,cOrd1x1,cv5,cOrd0x0,cv6];try decide +kernel
theorem bOrd6x5:evalRank referenceB 6 5=11968:=by
  rw [evalRankStep];change binom 5 0*referenceB 1*evalRank referenceB 5 5+(binom 5 1*referenceB 2*evalRank referenceB 4 4+(binom 5 2*referenceB 3*evalRank referenceB 3 3+(binom 5 3*referenceB 4*evalRank referenceB 2 2+(binom 5 4*referenceB 5*evalRank referenceB 1 1+(binom 5 5*referenceB 6*evalRank referenceB 0 0+(0))))))=11968;rw [bOrd5x5,bOrd4x4,bOrd3x3,bOrd2x2,bOrd1x1,bOrd0x0];try decide +kernel
theorem cOrd7x0:rankG 7 0=1:=by
  rw [rankGStep];change binom 6 0*ordinaryC 1*rankG 6 0+(0)=1;rw [cOrd6x0,cv1];try decide +kernel
theorem bOrd7x0:evalRank referenceB 7 0=1:=by
  rw [evalRankStep];change binom 6 0*referenceB 1*evalRank referenceB 6 0+(0)=1;rw [bOrd6x0];try decide +kernel
theorem cOrd7x1:rankG 7 1=21:=by
  rw [rankGStep];change binom 6 0*ordinaryC 1*rankG 6 1+(binom 6 1*ordinaryC 2*rankG 5 0+(0))=21;rw [cOrd6x1,cv1,cOrd5x0,cv2];try decide +kernel
theorem bOrd7x1:evalRank referenceB 7 1=0:=by
  rw [evalRankStep];change binom 6 0*referenceB 1*evalRank referenceB 6 1+(binom 6 1*referenceB 2*evalRank referenceB 5 0+(0))=0;rw [bOrd6x1,bOrd5x0];try decide +kernel
theorem cOrd7x2:rankG 7 2=245:=by
  rw [rankGStep];change binom 6 0*ordinaryC 1*rankG 6 2+(binom 6 1*ordinaryC 2*rankG 5 1+(binom 6 2*ordinaryC 3*rankG 4 0+(0)))=245;rw [cOrd6x2,cv1,cOrd5x1,cv2,cOrd4x0,cv3];try decide +kernel
theorem bOrd7x2:evalRank referenceB 7 2=35:=by
  rw [evalRankStep];change binom 6 0*referenceB 1*evalRank referenceB 6 2+(binom 6 1*referenceB 2*evalRank referenceB 5 1+(binom 6 2*referenceB 3*evalRank referenceB 4 0+(0)))=35;rw [bOrd6x2,bOrd5x1,bOrd4x0];try decide +kernel
theorem cOrd7x3:rankG 7 3=2275:=by
  rw [rankGStep];change binom 6 0*ordinaryC 1*rankG 6 3+(binom 6 1*ordinaryC 2*rankG 5 2+(binom 6 2*ordinaryC 3*rankG 4 1+(binom 6 3*ordinaryC 4*rankG 3 0+(0))))=2275;rw [cOrd6x3,cv1,cOrd5x2,cv2,cOrd4x1,cv3,cOrd3x0,cv4];try decide +kernel
theorem bOrd7x3:evalRank referenceB 7 3=350:=by
  rw [evalRankStep];change binom 6 0*referenceB 1*evalRank referenceB 6 3+(binom 6 1*referenceB 2*evalRank referenceB 5 2+(binom 6 2*referenceB 3*evalRank referenceB 4 1+(binom 6 3*referenceB 4*evalRank referenceB 3 0+(0))))=350;rw [bOrd6x3,bOrd5x2,bOrd4x1,bOrd3x0];try decide +kernel
theorem cOrd7x4:rankG 7 4=20818:=by
  rw [rankGStep];change binom 6 0*ordinaryC 1*rankG 6 4+(binom 6 1*ordinaryC 2*rankG 5 3+(binom 6 2*ordinaryC 3*rankG 4 2+(binom 6 3*ordinaryC 4*rankG 3 1+(binom 6 4*ordinaryC 5*rankG 2 0+(0)))))=20818;rw [cOrd6x4,cv1,cOrd5x3,cv2,cOrd4x2,cv3,cOrd3x1,cv4,cOrd2x0,cv5];try decide +kernel
theorem bOrd7x4:evalRank referenceB 7 4=5383:=by
  rw [evalRankStep];change binom 6 0*referenceB 1*evalRank referenceB 6 4+(binom 6 1*referenceB 2*evalRank referenceB 5 3+(binom 6 2*referenceB 3*evalRank referenceB 4 2+(binom 6 3*referenceB 4*evalRank referenceB 3 1+(binom 6 4*referenceB 5*evalRank referenceB 2 0+(0)))))=5383;rw [bOrd6x4,bOrd5x3,bOrd4x2,bOrd3x1,bOrd2x0];try decide +kernel
theorem cOrd7x5:rankG 7 5=207536:=by
  rw [rankGStep];change binom 6 0*ordinaryC 1*rankG 6 5+(binom 6 1*ordinaryC 2*rankG 5 4+(binom 6 2*ordinaryC 3*rankG 4 3+(binom 6 3*ordinaryC 4*rankG 3 2+(binom 6 4*ordinaryC 5*rankG 2 1+(binom 6 5*ordinaryC 6*rankG 1 0+(0))))))=207536;rw [cOrd6x5,cv1,cOrd5x4,cv2,cOrd4x3,cv3,cOrd3x2,cv4,cOrd2x1,cv5,cOrd1x0,cv6];try decide +kernel
theorem bOrd7x5:evalRank referenceB 7 5=84126:=by
  rw [evalRankStep];change binom 6 0*referenceB 1*evalRank referenceB 6 5+(binom 6 1*referenceB 2*evalRank referenceB 5 4+(binom 6 2*referenceB 3*evalRank referenceB 4 3+(binom 6 3*referenceB 4*evalRank referenceB 3 2+(binom 6 4*referenceB 5*evalRank referenceB 2 1+(binom 6 5*referenceB 6*evalRank referenceB 1 0+(0))))))=84126;rw [bOrd6x5,bOrd5x4,bOrd4x3,bOrd3x2,bOrd2x1,bOrd1x0];try decide +kernel
theorem cOrd8x0:rankG 8 0=1:=by
  rw [rankGStep];change binom 7 0*ordinaryC 1*rankG 7 0+(0)=1;rw [cOrd7x0,cv1];try decide +kernel
theorem bOrd8x0:evalRank referenceB 8 0=1:=by
  rw [evalRankStep];change binom 7 0*referenceB 1*evalRank referenceB 7 0+(0)=1;rw [bOrd7x0];try decide +kernel
theorem cOrd8x1:rankG 8 1=28:=by
  rw [rankGStep];change binom 7 0*ordinaryC 1*rankG 7 1+(binom 7 1*ordinaryC 2*rankG 6 0+(0))=28;rw [cOrd7x1,cv1,cOrd6x0,cv2];try decide +kernel
theorem bOrd8x1:evalRank referenceB 8 1=0:=by
  rw [evalRankStep];change binom 7 0*referenceB 1*evalRank referenceB 7 1+(binom 7 1*referenceB 2*evalRank referenceB 6 0+(0))=0;rw [bOrd7x1,bOrd6x0];try decide +kernel
theorem cOrd8x2:rankG 8 2=434:=by
  rw [rankGStep];change binom 7 0*ordinaryC 1*rankG 7 2+(binom 7 1*ordinaryC 2*rankG 6 1+(binom 7 2*ordinaryC 3*rankG 5 0+(0)))=434;rw [cOrd7x2,cv1,cOrd6x1,cv2,cOrd5x0,cv3];try decide +kernel
theorem bOrd8x2:evalRank referenceB 8 2=56:=by
  rw [evalRankStep];change binom 7 0*referenceB 1*evalRank referenceB 7 2+(binom 7 1*referenceB 2*evalRank referenceB 6 1+(binom 7 2*referenceB 3*evalRank referenceB 5 0+(0)))=56;rw [bOrd7x2,bOrd6x1,bOrd5x0];try decide +kernel
theorem cOrd8x3:rankG 8 3=5320:=by
  rw [rankGStep];change binom 7 0*ordinaryC 1*rankG 7 3+(binom 7 1*ordinaryC 2*rankG 6 2+(binom 7 2*ordinaryC 3*rankG 5 1+(binom 7 3*ordinaryC 4*rankG 4 0+(0))))=5320;rw [cOrd7x3,cv1,cOrd6x2,cv2,cOrd5x1,cv3,cOrd4x0,cv4];try decide +kernel
theorem bOrd8x3:evalRank referenceB 8 3=700:=by
  rw [evalRankStep];change binom 7 0*referenceB 1*evalRank referenceB 7 3+(binom 7 1*referenceB 2*evalRank referenceB 6 2+(binom 7 2*referenceB 3*evalRank referenceB 5 1+(binom 7 3*referenceB 4*evalRank referenceB 4 0+(0))))=700;rw [bOrd7x3,bOrd6x2,bOrd5x1,bOrd4x0];try decide +kernel
theorem cOrd8x4:rankG 8 4=64673:=by
  rw [rankGStep];change binom 7 0*ordinaryC 1*rankG 7 4+(binom 7 1*ordinaryC 2*rankG 6 3+(binom 7 2*ordinaryC 3*rankG 5 2+(binom 7 3*ordinaryC 4*rankG 4 1+(binom 7 4*ordinaryC 5*rankG 3 0+(0)))))=64673;rw [cOrd7x4,cv1,cOrd6x3,cv2,cOrd5x2,cv3,cOrd4x1,cv4,cOrd3x0,cv5];try decide +kernel
theorem bOrd8x4:evalRank referenceB 8 4=14448:=by
  rw [evalRankStep];change binom 7 0*referenceB 1*evalRank referenceB 7 4+(binom 7 1*referenceB 2*evalRank referenceB 6 3+(binom 7 2*referenceB 3*evalRank referenceB 5 2+(binom 7 3*referenceB 4*evalRank referenceB 4 1+(binom 7 4*referenceB 5*evalRank referenceB 3 0+(0)))))=14448;rw [bOrd7x4,bOrd6x3,bOrd5x2,bOrd4x1,bOrd3x0];try decide +kernel
theorem cOrd8x5:rankG 8 5=925036:=by
  rw [rankGStep];change binom 7 0*ordinaryC 1*rankG 7 5+(binom 7 1*ordinaryC 2*rankG 6 4+(binom 7 2*ordinaryC 3*rankG 5 3+(binom 7 3*ordinaryC 4*rankG 4 2+(binom 7 4*ordinaryC 5*rankG 3 1+(binom 7 5*ordinaryC 6*rankG 2 0+(0))))))=925036;rw [cOrd7x5,cv1,cOrd6x4,cv2,cOrd5x3,cv3,cOrd4x2,cv4,cOrd3x1,cv5,cOrd2x0,cv6];try decide +kernel
theorem bOrd8x5:evalRank referenceB 8 5=337904:=by
  rw [evalRankStep];change binom 7 0*referenceB 1*evalRank referenceB 7 5+(binom 7 1*referenceB 2*evalRank referenceB 6 4+(binom 7 2*referenceB 3*evalRank referenceB 5 3+(binom 7 3*referenceB 4*evalRank referenceB 4 2+(binom 7 4*referenceB 5*evalRank referenceB 3 1+(binom 7 5*referenceB 6*evalRank referenceB 2 0+(0))))))=337904;rw [bOrd7x5,bOrd6x4,bOrd5x3,bOrd4x2,bOrd3x1,bOrd2x0];try decide +kernel
theorem cOrd9x0:rankG 9 0=1:=by
  rw [rankGStep];change binom 8 0*ordinaryC 1*rankG 8 0+(0)=1;rw [cOrd8x0,cv1];try decide +kernel
theorem bOrd9x0:evalRank referenceB 9 0=1:=by
  rw [evalRankStep];change binom 8 0*referenceB 1*evalRank referenceB 8 0+(0)=1;rw [bOrd8x0];try decide +kernel
theorem cOrd9x1:rankG 9 1=36:=by
  rw [rankGStep];change binom 8 0*ordinaryC 1*rankG 8 1+(binom 8 1*ordinaryC 2*rankG 7 0+(0))=36;rw [cOrd8x1,cv1,cOrd7x0,cv2];try decide +kernel
theorem bOrd9x1:evalRank referenceB 9 1=0:=by
  rw [evalRankStep];change binom 8 0*referenceB 1*evalRank referenceB 8 1+(binom 8 1*referenceB 2*evalRank referenceB 7 0+(0))=0;rw [bOrd8x1,bOrd7x0];try decide +kernel
theorem cOrd9x2:rankG 9 2=714:=by
  rw [rankGStep];change binom 8 0*ordinaryC 1*rankG 8 2+(binom 8 1*ordinaryC 2*rankG 7 1+(binom 8 2*ordinaryC 3*rankG 6 0+(0)))=714;rw [cOrd8x2,cv1,cOrd7x1,cv2,cOrd6x0,cv3];try decide +kernel
theorem bOrd9x2:evalRank referenceB 9 2=84:=by
  rw [evalRankStep];change binom 8 0*referenceB 1*evalRank referenceB 8 2+(binom 8 1*referenceB 2*evalRank referenceB 7 1+(binom 8 2*referenceB 3*evalRank referenceB 6 0+(0)))=84;rw [bOrd8x2,bOrd7x1,bOrd6x0];try decide +kernel
theorem cOrd9x3:rankG 9 3=11088:=by
  rw [rankGStep];change binom 8 0*ordinaryC 1*rankG 8 3+(binom 8 1*ordinaryC 2*rankG 7 2+(binom 8 2*ordinaryC 3*rankG 6 1+(binom 8 3*ordinaryC 4*rankG 5 0+(0))))=11088;rw [cOrd8x3,cv1,cOrd7x2,cv2,cOrd6x1,cv3,cOrd5x0,cv4];try decide +kernel
theorem bOrd9x3:evalRank referenceB 9 3=1260:=by
  rw [evalRankStep];change binom 8 0*referenceB 1*evalRank referenceB 8 3+(binom 8 1*referenceB 2*evalRank referenceB 7 2+(binom 8 2*referenceB 3*evalRank referenceB 6 1+(binom 8 3*referenceB 4*evalRank referenceB 5 0+(0))))=1260;rw [bOrd8x3,bOrd7x2,bOrd6x1,bOrd5x0];try decide +kernel
theorem cOrd9x4:rankG 9 4=169113:=by
  rw [rankGStep];change binom 8 0*ordinaryC 1*rankG 8 4+(binom 8 1*ordinaryC 2*rankG 7 3+(binom 8 2*ordinaryC 3*rankG 6 2+(binom 8 3*ordinaryC 4*rankG 5 1+(binom 8 4*ordinaryC 5*rankG 4 0+(0)))))=169113;rw [cOrd8x4,cv1,cOrd7x3,cv2,cOrd6x2,cv3,cOrd5x1,cv4,cOrd4x0,cv5];try decide +kernel
theorem bOrd9x4:evalRank referenceB 9 4=32718:=by
  rw [evalRankStep];change binom 8 0*referenceB 1*evalRank referenceB 8 4+(binom 8 1*referenceB 2*evalRank referenceB 7 3+(binom 8 2*referenceB 3*evalRank referenceB 6 2+(binom 8 3*referenceB 4*evalRank referenceB 5 1+(binom 8 4*referenceB 5*evalRank referenceB 4 0+(0)))))=32718;rw [bOrd8x4,bOrd7x3,bOrd6x2,bOrd5x1,bOrd4x0];try decide +kernel
theorem cOrd9x5:rankG 9 5=3102204:=by
  rw [rankGStep];change binom 8 0*ordinaryC 1*rankG 8 5+(binom 8 1*ordinaryC 2*rankG 7 4+(binom 8 2*ordinaryC 3*rankG 6 3+(binom 8 3*ordinaryC 4*rankG 5 2+(binom 8 4*ordinaryC 5*rankG 4 1+(binom 8 5*ordinaryC 6*rankG 3 0+(0))))))=3102204;rw [cOrd8x5,cv1,cOrd7x4,cv2,cOrd6x3,cv3,cOrd5x2,cv4,cOrd4x1,cv5,cOrd3x0,cv6];try decide +kernel
theorem bOrd9x5:evalRank referenceB 9 5=1017912:=by
  rw [evalRankStep];change binom 8 0*referenceB 1*evalRank referenceB 8 5+(binom 8 1*referenceB 2*evalRank referenceB 7 4+(binom 8 2*referenceB 3*evalRank referenceB 6 3+(binom 8 3*referenceB 4*evalRank referenceB 5 2+(binom 8 4*referenceB 5*evalRank referenceB 4 1+(binom 8 5*referenceB 6*evalRank referenceB 3 0+(0))))))=1017912;rw [bOrd8x5,bOrd7x4,bOrd6x3,bOrd5x2,bOrd4x1,bOrd3x0];try decide +kernel
theorem cOrd10x0:rankG 10 0=1:=by
  rw [rankGStep];change binom 9 0*ordinaryC 1*rankG 9 0+(0)=1;rw [cOrd9x0,cv1];try decide +kernel
theorem bOrd10x0:evalRank referenceB 10 0=1:=by
  rw [evalRankStep];change binom 9 0*referenceB 1*evalRank referenceB 9 0+(0)=1;rw [bOrd9x0];try decide +kernel
theorem cOrd10x1:rankG 10 1=45:=by
  rw [rankGStep];change binom 9 0*ordinaryC 1*rankG 9 1+(binom 9 1*ordinaryC 2*rankG 8 0+(0))=45;rw [cOrd9x1,cv1,cOrd8x0,cv2];try decide +kernel
theorem bOrd10x1:evalRank referenceB 10 1=0:=by
  rw [evalRankStep];change binom 9 0*referenceB 1*evalRank referenceB 9 1+(binom 9 1*referenceB 2*evalRank referenceB 8 0+(0))=0;rw [bOrd9x1,bOrd8x0];try decide +kernel
theorem cOrd10x2:rankG 10 2=1110:=by
  rw [rankGStep];change binom 9 0*ordinaryC 1*rankG 9 2+(binom 9 1*ordinaryC 2*rankG 8 1+(binom 9 2*ordinaryC 3*rankG 7 0+(0)))=1110;rw [cOrd9x2,cv1,cOrd8x1,cv2,cOrd7x0,cv3];try decide +kernel
theorem bOrd10x2:evalRank referenceB 10 2=120:=by
  rw [evalRankStep];change binom 9 0*referenceB 1*evalRank referenceB 9 2+(binom 9 1*referenceB 2*evalRank referenceB 8 1+(binom 9 2*referenceB 3*evalRank referenceB 7 0+(0)))=120;rw [bOrd9x2,bOrd8x1,bOrd7x0];try decide +kernel
theorem cOrd10x3:rankG 10 3=21210:=by
  rw [rankGStep];change binom 9 0*ordinaryC 1*rankG 9 3+(binom 9 1*ordinaryC 2*rankG 8 2+(binom 9 2*ordinaryC 3*rankG 7 1+(binom 9 3*ordinaryC 4*rankG 6 0+(0))))=21210;rw [cOrd9x3,cv1,cOrd8x2,cv2,cOrd7x1,cv3,cOrd6x0,cv4];try decide +kernel
theorem bOrd10x3:evalRank referenceB 10 3=2100:=by
  rw [evalRankStep];change binom 9 0*referenceB 1*evalRank referenceB 9 3+(binom 9 1*referenceB 2*evalRank referenceB 8 2+(binom 9 2*referenceB 3*evalRank referenceB 7 1+(binom 9 3*referenceB 4*evalRank referenceB 6 0+(0))))=2100;rw [bOrd9x3,bOrd8x2,bOrd7x1,bOrd6x0];try decide +kernel
theorem cOrd10x4:rankG 10 4=391881:=by
  rw [rankGStep];change binom 9 0*ordinaryC 1*rankG 9 4+(binom 9 1*ordinaryC 2*rankG 8 3+(binom 9 2*ordinaryC 3*rankG 7 2+(binom 9 3*ordinaryC 4*rankG 6 1+(binom 9 4*ordinaryC 5*rankG 5 0+(0)))))=391881;rw [cOrd9x4,cv1,cOrd8x3,cv2,cOrd7x2,cv3,cOrd6x1,cv4,cOrd5x0,cv5];try decide +kernel
theorem bOrd10x4:evalRank referenceB 10 4=65856:=by
  rw [evalRankStep];change binom 9 0*referenceB 1*evalRank referenceB 9 4+(binom 9 1*referenceB 2*evalRank referenceB 8 3+(binom 9 2*referenceB 3*evalRank referenceB 7 2+(binom 9 3*referenceB 4*evalRank referenceB 6 1+(binom 9 4*referenceB 5*evalRank referenceB 5 0+(0)))))=65856;rw [bOrd9x4,bOrd8x3,bOrd7x2,bOrd6x1,bOrd5x0];try decide +kernel
theorem cOrd10x5:rankG 10 5=8692845:=by
  rw [rankGStep];change binom 9 0*ordinaryC 1*rankG 9 5+(binom 9 1*ordinaryC 2*rankG 8 4+(binom 9 2*ordinaryC 3*rankG 7 3+(binom 9 3*ordinaryC 4*rankG 6 2+(binom 9 4*ordinaryC 5*rankG 5 1+(binom 9 5*ordinaryC 6*rankG 4 0+(0))))))=8692845;rw [cOrd9x5,cv1,cOrd8x4,cv2,cOrd7x3,cv3,cOrd6x2,cv4,cOrd5x1,cv5,cOrd4x0,cv6];try decide +kernel
theorem bOrd10x5:evalRank referenceB 10 5=2555280:=by
  rw [evalRankStep];change binom 9 0*referenceB 1*evalRank referenceB 9 5+(binom 9 1*referenceB 2*evalRank referenceB 8 4+(binom 9 2*referenceB 3*evalRank referenceB 7 3+(binom 9 3*referenceB 4*evalRank referenceB 6 2+(binom 9 4*referenceB 5*evalRank referenceB 5 1+(binom 9 5*referenceB 6*evalRank referenceB 4 0+(0))))))=2555280;rw [bOrd9x5,bOrd8x4,bOrd7x3,bOrd6x2,bOrd5x1,bOrd4x0];try decide +kernel
end A5.Components

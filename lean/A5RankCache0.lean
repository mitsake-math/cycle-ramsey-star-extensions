import A5FeasibleTotals
namespace A5.Components
open TCount
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem cv1:ordinaryC 1=1:=by rw [ordinaryComponentRecurrence];change 2^(pairsN 1)-(0)=1;try decide +kernel
theorem cv2:ordinaryC 2=1:=by rw [ordinaryComponentRecurrence];change 2^(pairsN 2)-(binom 1 0*ordinaryC 1*2^(pairsN 1)+(0))=1;rw [cv1];try decide +kernel
theorem cv3:ordinaryC 3=4:=by rw [ordinaryComponentRecurrence];change 2^(pairsN 3)-(binom 2 0*ordinaryC 1*2^(pairsN 2)+(binom 2 1*ordinaryC 2*2^(pairsN 1)+(0)))=4;rw [cv1,cv2];try decide +kernel
theorem cv4:ordinaryC 4=38:=by rw [ordinaryComponentRecurrence];change 2^(pairsN 4)-(binom 3 0*ordinaryC 1*2^(pairsN 3)+(binom 3 1*ordinaryC 2*2^(pairsN 2)+(binom 3 2*ordinaryC 3*2^(pairsN 1)+(0))))=38;rw [cv1,cv2,cv3];try decide +kernel
theorem cv5:ordinaryC 5=728:=by rw [ordinaryComponentRecurrence];change 2^(pairsN 5)-(binom 4 0*ordinaryC 1*2^(pairsN 4)+(binom 4 1*ordinaryC 2*2^(pairsN 3)+(binom 4 2*ordinaryC 3*2^(pairsN 2)+(binom 4 3*ordinaryC 4*2^(pairsN 1)+(0)))))=728;rw [cv1,cv2,cv3,cv4];try decide +kernel
theorem cv6:ordinaryC 6=26704:=by rw [ordinaryComponentRecurrence];change 2^(pairsN 6)-(binom 5 0*ordinaryC 1*2^(pairsN 5)+(binom 5 1*ordinaryC 2*2^(pairsN 4)+(binom 5 2*ordinaryC 3*2^(pairsN 3)+(binom 5 3*ordinaryC 4*2^(pairsN 2)+(binom 5 4*ordinaryC 5*2^(pairsN 1)+(0))))))=26704;rw [cv1,cv2,cv3,cv4,cv5];try decide +kernel
theorem cOrd0x0:rankG 0 0=1:=by
  rw [rankG];try decide
theorem bOrd0x0:evalRank referenceB 0 0=1:=by
  rw [evalRank];try decide
theorem cOrd0x1:rankG 0 1=0:=by
  rw [rankG];try decide
theorem bOrd0x1:evalRank referenceB 0 1=0:=by
  rw [evalRank];try decide
theorem cOrd0x2:rankG 0 2=0:=by
  rw [rankG];try decide
theorem bOrd0x2:evalRank referenceB 0 2=0:=by
  rw [evalRank];try decide
theorem cOrd0x3:rankG 0 3=0:=by
  rw [rankG];try decide
theorem bOrd0x3:evalRank referenceB 0 3=0:=by
  rw [evalRank];try decide
theorem cOrd0x4:rankG 0 4=0:=by
  rw [rankG];try decide
theorem bOrd0x4:evalRank referenceB 0 4=0:=by
  rw [evalRank];try decide
theorem cOrd0x5:rankG 0 5=0:=by
  rw [rankG];try decide
theorem bOrd0x5:evalRank referenceB 0 5=0:=by
  rw [evalRank];try decide
theorem cOrd1x0:rankG 1 0=1:=by
  rw [rankGStep];change binom 0 0*ordinaryC 1*rankG 0 0+(0)=1;rw [cOrd0x0,cv1];try decide +kernel
theorem bOrd1x0:evalRank referenceB 1 0=1:=by
  rw [evalRankStep];change binom 0 0*referenceB 1*evalRank referenceB 0 0+(0)=1;rw [bOrd0x0];try decide +kernel
theorem cOrd1x1:rankG 1 1=0:=by
  rw [rankGStep];change binom 0 0*ordinaryC 1*rankG 0 1+(0)=0;rw [cOrd0x1,cv1];try decide +kernel
theorem bOrd1x1:evalRank referenceB 1 1=0:=by
  rw [evalRankStep];change binom 0 0*referenceB 1*evalRank referenceB 0 1+(0)=0;rw [bOrd0x1];try decide +kernel
theorem cOrd1x2:rankG 1 2=0:=by
  rw [rankGStep];change binom 0 0*ordinaryC 1*rankG 0 2+(0)=0;rw [cOrd0x2,cv1];try decide +kernel
theorem bOrd1x2:evalRank referenceB 1 2=0:=by
  rw [evalRankStep];change binom 0 0*referenceB 1*evalRank referenceB 0 2+(0)=0;rw [bOrd0x2];try decide +kernel
theorem cOrd1x3:rankG 1 3=0:=by
  rw [rankGStep];change binom 0 0*ordinaryC 1*rankG 0 3+(0)=0;rw [cOrd0x3,cv1];try decide +kernel
theorem bOrd1x3:evalRank referenceB 1 3=0:=by
  rw [evalRankStep];change binom 0 0*referenceB 1*evalRank referenceB 0 3+(0)=0;rw [bOrd0x3];try decide +kernel
theorem cOrd1x4:rankG 1 4=0:=by
  rw [rankGStep];change binom 0 0*ordinaryC 1*rankG 0 4+(0)=0;rw [cOrd0x4,cv1];try decide +kernel
theorem bOrd1x4:evalRank referenceB 1 4=0:=by
  rw [evalRankStep];change binom 0 0*referenceB 1*evalRank referenceB 0 4+(0)=0;rw [bOrd0x4];try decide +kernel
theorem cOrd1x5:rankG 1 5=0:=by
  rw [rankGStep];change binom 0 0*ordinaryC 1*rankG 0 5+(0)=0;rw [cOrd0x5,cv1];try decide +kernel
theorem bOrd1x5:evalRank referenceB 1 5=0:=by
  rw [evalRankStep];change binom 0 0*referenceB 1*evalRank referenceB 0 5+(0)=0;rw [bOrd0x5];try decide +kernel
theorem cOrd2x0:rankG 2 0=1:=by
  rw [rankGStep];change binom 1 0*ordinaryC 1*rankG 1 0+(0)=1;rw [cOrd1x0,cv1];try decide +kernel
theorem bOrd2x0:evalRank referenceB 2 0=1:=by
  rw [evalRankStep];change binom 1 0*referenceB 1*evalRank referenceB 1 0+(0)=1;rw [bOrd1x0];try decide +kernel
theorem cOrd2x1:rankG 2 1=1:=by
  rw [rankGStep];change binom 1 0*ordinaryC 1*rankG 1 1+(binom 1 1*ordinaryC 2*rankG 0 0+(0))=1;rw [cOrd1x1,cv1,cOrd0x0,cv2];try decide +kernel
theorem bOrd2x1:evalRank referenceB 2 1=0:=by
  rw [evalRankStep];change binom 1 0*referenceB 1*evalRank referenceB 1 1+(binom 1 1*referenceB 2*evalRank referenceB 0 0+(0))=0;rw [bOrd1x1,bOrd0x0];try decide +kernel
theorem cOrd2x2:rankG 2 2=0:=by
  rw [rankGStep];change binom 1 0*ordinaryC 1*rankG 1 2+(binom 1 1*ordinaryC 2*rankG 0 1+(0))=0;rw [cOrd1x2,cv1,cOrd0x1,cv2];try decide +kernel
theorem bOrd2x2:evalRank referenceB 2 2=0:=by
  rw [evalRankStep];change binom 1 0*referenceB 1*evalRank referenceB 1 2+(binom 1 1*referenceB 2*evalRank referenceB 0 1+(0))=0;rw [bOrd1x2,bOrd0x1];try decide +kernel
theorem cOrd2x3:rankG 2 3=0:=by
  rw [rankGStep];change binom 1 0*ordinaryC 1*rankG 1 3+(binom 1 1*ordinaryC 2*rankG 0 2+(0))=0;rw [cOrd1x3,cv1,cOrd0x2,cv2];try decide +kernel
theorem bOrd2x3:evalRank referenceB 2 3=0:=by
  rw [evalRankStep];change binom 1 0*referenceB 1*evalRank referenceB 1 3+(binom 1 1*referenceB 2*evalRank referenceB 0 2+(0))=0;rw [bOrd1x3,bOrd0x2];try decide +kernel
theorem cOrd2x4:rankG 2 4=0:=by
  rw [rankGStep];change binom 1 0*ordinaryC 1*rankG 1 4+(binom 1 1*ordinaryC 2*rankG 0 3+(0))=0;rw [cOrd1x4,cv1,cOrd0x3,cv2];try decide +kernel
theorem bOrd2x4:evalRank referenceB 2 4=0:=by
  rw [evalRankStep];change binom 1 0*referenceB 1*evalRank referenceB 1 4+(binom 1 1*referenceB 2*evalRank referenceB 0 3+(0))=0;rw [bOrd1x4,bOrd0x3];try decide +kernel
theorem cOrd2x5:rankG 2 5=0:=by
  rw [rankGStep];change binom 1 0*ordinaryC 1*rankG 1 5+(binom 1 1*ordinaryC 2*rankG 0 4+(0))=0;rw [cOrd1x5,cv1,cOrd0x4,cv2];try decide +kernel
theorem bOrd2x5:evalRank referenceB 2 5=0:=by
  rw [evalRankStep];change binom 1 0*referenceB 1*evalRank referenceB 1 5+(binom 1 1*referenceB 2*evalRank referenceB 0 4+(0))=0;rw [bOrd1x5,bOrd0x4];try decide +kernel
theorem cOrd3x0:rankG 3 0=1:=by
  rw [rankGStep];change binom 2 0*ordinaryC 1*rankG 2 0+(0)=1;rw [cOrd2x0,cv1];try decide +kernel
theorem bOrd3x0:evalRank referenceB 3 0=1:=by
  rw [evalRankStep];change binom 2 0*referenceB 1*evalRank referenceB 2 0+(0)=1;rw [bOrd2x0];try decide +kernel
theorem cOrd3x1:rankG 3 1=3:=by
  rw [rankGStep];change binom 2 0*ordinaryC 1*rankG 2 1+(binom 2 1*ordinaryC 2*rankG 1 0+(0))=3;rw [cOrd2x1,cv1,cOrd1x0,cv2];try decide +kernel
theorem bOrd3x1:evalRank referenceB 3 1=0:=by
  rw [evalRankStep];change binom 2 0*referenceB 1*evalRank referenceB 2 1+(binom 2 1*referenceB 2*evalRank referenceB 1 0+(0))=0;rw [bOrd2x1,bOrd1x0];try decide +kernel
theorem cOrd3x2:rankG 3 2=4:=by
  rw [rankGStep];change binom 2 0*ordinaryC 1*rankG 2 2+(binom 2 1*ordinaryC 2*rankG 1 1+(binom 2 2*ordinaryC 3*rankG 0 0+(0)))=4;rw [cOrd2x2,cv1,cOrd1x1,cv2,cOrd0x0,cv3];try decide +kernel
theorem bOrd3x2:evalRank referenceB 3 2=1:=by
  rw [evalRankStep];change binom 2 0*referenceB 1*evalRank referenceB 2 2+(binom 2 1*referenceB 2*evalRank referenceB 1 1+(binom 2 2*referenceB 3*evalRank referenceB 0 0+(0)))=1;rw [bOrd2x2,bOrd1x1,bOrd0x0];try decide +kernel
theorem cOrd3x3:rankG 3 3=0:=by
  rw [rankGStep];change binom 2 0*ordinaryC 1*rankG 2 3+(binom 2 1*ordinaryC 2*rankG 1 2+(binom 2 2*ordinaryC 3*rankG 0 1+(0)))=0;rw [cOrd2x3,cv1,cOrd1x2,cv2,cOrd0x1,cv3];try decide +kernel
theorem bOrd3x3:evalRank referenceB 3 3=0:=by
  rw [evalRankStep];change binom 2 0*referenceB 1*evalRank referenceB 2 3+(binom 2 1*referenceB 2*evalRank referenceB 1 2+(binom 2 2*referenceB 3*evalRank referenceB 0 1+(0)))=0;rw [bOrd2x3,bOrd1x2,bOrd0x1];try decide +kernel
theorem cOrd3x4:rankG 3 4=0:=by
  rw [rankGStep];change binom 2 0*ordinaryC 1*rankG 2 4+(binom 2 1*ordinaryC 2*rankG 1 3+(binom 2 2*ordinaryC 3*rankG 0 2+(0)))=0;rw [cOrd2x4,cv1,cOrd1x3,cv2,cOrd0x2,cv3];try decide +kernel
theorem bOrd3x4:evalRank referenceB 3 4=0:=by
  rw [evalRankStep];change binom 2 0*referenceB 1*evalRank referenceB 2 4+(binom 2 1*referenceB 2*evalRank referenceB 1 3+(binom 2 2*referenceB 3*evalRank referenceB 0 2+(0)))=0;rw [bOrd2x4,bOrd1x3,bOrd0x2];try decide +kernel
theorem cOrd3x5:rankG 3 5=0:=by
  rw [rankGStep];change binom 2 0*ordinaryC 1*rankG 2 5+(binom 2 1*ordinaryC 2*rankG 1 4+(binom 2 2*ordinaryC 3*rankG 0 3+(0)))=0;rw [cOrd2x5,cv1,cOrd1x4,cv2,cOrd0x3,cv3];try decide +kernel
theorem bOrd3x5:evalRank referenceB 3 5=0:=by
  rw [evalRankStep];change binom 2 0*referenceB 1*evalRank referenceB 2 5+(binom 2 1*referenceB 2*evalRank referenceB 1 4+(binom 2 2*referenceB 3*evalRank referenceB 0 3+(0)))=0;rw [bOrd2x5,bOrd1x4,bOrd0x3];try decide +kernel
theorem cOrd4x0:rankG 4 0=1:=by
  rw [rankGStep];change binom 3 0*ordinaryC 1*rankG 3 0+(0)=1;rw [cOrd3x0,cv1];try decide +kernel
theorem bOrd4x0:evalRank referenceB 4 0=1:=by
  rw [evalRankStep];change binom 3 0*referenceB 1*evalRank referenceB 3 0+(0)=1;rw [bOrd3x0];try decide +kernel
theorem cOrd4x1:rankG 4 1=6:=by
  rw [rankGStep];change binom 3 0*ordinaryC 1*rankG 3 1+(binom 3 1*ordinaryC 2*rankG 2 0+(0))=6;rw [cOrd3x1,cv1,cOrd2x0,cv2];try decide +kernel
theorem bOrd4x1:evalRank referenceB 4 1=0:=by
  rw [evalRankStep];change binom 3 0*referenceB 1*evalRank referenceB 3 1+(binom 3 1*referenceB 2*evalRank referenceB 2 0+(0))=0;rw [bOrd3x1,bOrd2x0];try decide +kernel
theorem cOrd4x2:rankG 4 2=19:=by
  rw [rankGStep];change binom 3 0*ordinaryC 1*rankG 3 2+(binom 3 1*ordinaryC 2*rankG 2 1+(binom 3 2*ordinaryC 3*rankG 1 0+(0)))=19;rw [cOrd3x2,cv1,cOrd2x1,cv2,cOrd1x0,cv3];try decide +kernel
theorem bOrd4x2:evalRank referenceB 4 2=4:=by
  rw [evalRankStep];change binom 3 0*referenceB 1*evalRank referenceB 3 2+(binom 3 1*referenceB 2*evalRank referenceB 2 1+(binom 3 2*referenceB 3*evalRank referenceB 1 0+(0)))=4;rw [bOrd3x2,bOrd2x1,bOrd1x0];try decide +kernel
theorem cOrd4x3:rankG 4 3=38:=by
  rw [rankGStep];change binom 3 0*ordinaryC 1*rankG 3 3+(binom 3 1*ordinaryC 2*rankG 2 2+(binom 3 2*ordinaryC 3*rankG 1 1+(binom 3 3*ordinaryC 4*rankG 0 0+(0))))=38;rw [cOrd3x3,cv1,cOrd2x2,cv2,cOrd1x1,cv3,cOrd0x0,cv4];try decide +kernel
theorem bOrd4x3:evalRank referenceB 4 3=10:=by
  rw [evalRankStep];change binom 3 0*referenceB 1*evalRank referenceB 3 3+(binom 3 1*referenceB 2*evalRank referenceB 2 2+(binom 3 2*referenceB 3*evalRank referenceB 1 1+(binom 3 3*referenceB 4*evalRank referenceB 0 0+(0))))=10;rw [bOrd3x3,bOrd2x2,bOrd1x1,bOrd0x0];try decide +kernel
theorem cOrd4x4:rankG 4 4=0:=by
  rw [rankGStep];change binom 3 0*ordinaryC 1*rankG 3 4+(binom 3 1*ordinaryC 2*rankG 2 3+(binom 3 2*ordinaryC 3*rankG 1 2+(binom 3 3*ordinaryC 4*rankG 0 1+(0))))=0;rw [cOrd3x4,cv1,cOrd2x3,cv2,cOrd1x2,cv3,cOrd0x1,cv4];try decide +kernel
theorem bOrd4x4:evalRank referenceB 4 4=0:=by
  rw [evalRankStep];change binom 3 0*referenceB 1*evalRank referenceB 3 4+(binom 3 1*referenceB 2*evalRank referenceB 2 3+(binom 3 2*referenceB 3*evalRank referenceB 1 2+(binom 3 3*referenceB 4*evalRank referenceB 0 1+(0))))=0;rw [bOrd3x4,bOrd2x3,bOrd1x2,bOrd0x1];try decide +kernel
theorem cOrd4x5:rankG 4 5=0:=by
  rw [rankGStep];change binom 3 0*ordinaryC 1*rankG 3 5+(binom 3 1*ordinaryC 2*rankG 2 4+(binom 3 2*ordinaryC 3*rankG 1 3+(binom 3 3*ordinaryC 4*rankG 0 2+(0))))=0;rw [cOrd3x5,cv1,cOrd2x4,cv2,cOrd1x3,cv3,cOrd0x2,cv4];try decide +kernel
theorem bOrd4x5:evalRank referenceB 4 5=0:=by
  rw [evalRankStep];change binom 3 0*referenceB 1*evalRank referenceB 3 5+(binom 3 1*referenceB 2*evalRank referenceB 2 4+(binom 3 2*referenceB 3*evalRank referenceB 1 3+(binom 3 3*referenceB 4*evalRank referenceB 0 2+(0))))=0;rw [bOrd3x5,bOrd2x4,bOrd1x3,bOrd0x2];try decide +kernel
theorem cOrd5x0:rankG 5 0=1:=by
  rw [rankGStep];change binom 4 0*ordinaryC 1*rankG 4 0+(0)=1;rw [cOrd4x0,cv1];try decide +kernel
theorem bOrd5x0:evalRank referenceB 5 0=1:=by
  rw [evalRankStep];change binom 4 0*referenceB 1*evalRank referenceB 4 0+(0)=1;rw [bOrd4x0];try decide +kernel
theorem cOrd5x1:rankG 5 1=10:=by
  rw [rankGStep];change binom 4 0*ordinaryC 1*rankG 4 1+(binom 4 1*ordinaryC 2*rankG 3 0+(0))=10;rw [cOrd4x1,cv1,cOrd3x0,cv2];try decide +kernel
theorem bOrd5x1:evalRank referenceB 5 1=0:=by
  rw [evalRankStep];change binom 4 0*referenceB 1*evalRank referenceB 4 1+(binom 4 1*referenceB 2*evalRank referenceB 3 0+(0))=0;rw [bOrd4x1,bOrd3x0];try decide +kernel
theorem cOrd5x2:rankG 5 2=55:=by
  rw [rankGStep];change binom 4 0*ordinaryC 1*rankG 4 2+(binom 4 1*ordinaryC 2*rankG 3 1+(binom 4 2*ordinaryC 3*rankG 2 0+(0)))=55;rw [cOrd4x2,cv1,cOrd3x1,cv2,cOrd2x0,cv3];try decide +kernel
theorem bOrd5x2:evalRank referenceB 5 2=10:=by
  rw [evalRankStep];change binom 4 0*referenceB 1*evalRank referenceB 4 2+(binom 4 1*referenceB 2*evalRank referenceB 3 1+(binom 4 2*referenceB 3*evalRank referenceB 2 0+(0)))=10;rw [bOrd4x2,bOrd3x1,bOrd2x0];try decide +kernel
theorem cOrd5x3:rankG 5 3=230:=by
  rw [rankGStep];change binom 4 0*ordinaryC 1*rankG 4 3+(binom 4 1*ordinaryC 2*rankG 3 2+(binom 4 2*ordinaryC 3*rankG 2 1+(binom 4 3*ordinaryC 4*rankG 1 0+(0))))=230;rw [cOrd4x3,cv1,cOrd3x2,cv2,cOrd2x1,cv3,cOrd1x0,cv4];try decide +kernel
theorem bOrd5x3:evalRank referenceB 5 3=50:=by
  rw [evalRankStep];change binom 4 0*referenceB 1*evalRank referenceB 4 3+(binom 4 1*referenceB 2*evalRank referenceB 3 2+(binom 4 2*referenceB 3*evalRank referenceB 2 1+(binom 4 3*referenceB 4*evalRank referenceB 1 0+(0))))=50;rw [bOrd4x3,bOrd3x2,bOrd2x1,bOrd1x0];try decide +kernel
theorem cOrd5x4:rankG 5 4=728:=by
  rw [rankGStep];change binom 4 0*ordinaryC 1*rankG 4 4+(binom 4 1*ordinaryC 2*rankG 3 3+(binom 4 2*ordinaryC 3*rankG 2 2+(binom 4 3*ordinaryC 4*rankG 1 1+(binom 4 4*ordinaryC 5*rankG 0 0+(0)))))=728;rw [cOrd4x4,cv1,cOrd3x3,cv2,cOrd2x2,cv3,cOrd1x1,cv4,cOrd0x0,cv5];try decide +kernel
theorem bOrd5x4:evalRank referenceB 5 4=253:=by
  rw [evalRankStep];change binom 4 0*referenceB 1*evalRank referenceB 4 4+(binom 4 1*referenceB 2*evalRank referenceB 3 3+(binom 4 2*referenceB 3*evalRank referenceB 2 2+(binom 4 3*referenceB 4*evalRank referenceB 1 1+(binom 4 4*referenceB 5*evalRank referenceB 0 0+(0)))))=253;rw [bOrd4x4,bOrd3x3,bOrd2x2,bOrd1x1,bOrd0x0];try decide +kernel
theorem cOrd5x5:rankG 5 5=0:=by
  rw [rankGStep];change binom 4 0*ordinaryC 1*rankG 4 5+(binom 4 1*ordinaryC 2*rankG 3 4+(binom 4 2*ordinaryC 3*rankG 2 3+(binom 4 3*ordinaryC 4*rankG 1 2+(binom 4 4*ordinaryC 5*rankG 0 1+(0)))))=0;rw [cOrd4x5,cv1,cOrd3x4,cv2,cOrd2x3,cv3,cOrd1x2,cv4,cOrd0x1,cv5];try decide +kernel
theorem bOrd5x5:evalRank referenceB 5 5=0:=by
  rw [evalRankStep];change binom 4 0*referenceB 1*evalRank referenceB 4 5+(binom 4 1*referenceB 2*evalRank referenceB 3 4+(binom 4 2*referenceB 3*evalRank referenceB 2 3+(binom 4 3*referenceB 4*evalRank referenceB 1 2+(binom 4 4*referenceB 5*evalRank referenceB 0 1+(0)))))=0;rw [bOrd4x5,bOrd3x4,bOrd2x3,bOrd1x2,bOrd0x1];try decide +kernel
end A5.Components

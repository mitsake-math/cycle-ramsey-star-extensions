import A5Row14Num0
import A5Row14Num1
import A5Row14Num2
import A5Row14Num3
import A5FourSlotFormula
import A5NineSpectra
namespace A5.Components
open TCount
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem leafFive:leafNumber 5=475:=by rw [leafEval 5 (by decide)];decide +kernel
theorem row8x8:WholeRow 8 4 10 (ThreeBins 4 4725 343140 526):=by
  apply rowByCounts (j:=326025) (l:=22366) (s:=321300) (by decide) (by decide) (by decide +kernel) (by decide)
  · rw [bridgeNumber,bridgeEvalSmall 10 4 (by decide),cOrd10x4,bOrd10x4]
  · change rankG 10 0+(rankG 10 1+(rankG 10 2+(rankG 10 3+0)))=22366
    rw [cOrd10x0,cOrd10x1,cOrd10x2,cOrd10x3]
  · rw [show 4-1=3 by decide,Hthree];decide +kernel
  · let H:=finiteHost 10;have hs:H.all.length=10:=by simp [H,finiteHost]
    have z:=mThreeS0 H;dsimp only at z ⊢;apply z.trans;rw [hs];simp only [numberA,numberOutside,Nat.reduceAdd,leafFive,cv4,cv3];decide +kernel
  · decide
  · decide
theorem row10x8:WholeRow 10 4 12 (ThreeBins 4 51975 1439955 947):=by
  apply rowByCounts (j:=1426095) (l:=66782) (s:=1374120) (by decide) (by decide) (by decide +kernel) (by decide)
  · rw [bridgeNumber,bridgeEvalSmall 12 4 (by decide),cOrd12x4,bOrd12x4]
  · change rankG 12 0+(rankG 12 1+(rankG 12 2+(rankG 12 3+0)))=66782
    rw [cOrd12x0,cOrd12x1,cOrd12x2,cOrd12x3]
  · rw [show 4-1=3 by decide,Hthree];decide +kernel
  · let H:=finiteHost 12;have hs:H.all.length=12:=by simp [H,finiteHost]
    have z:=mThreeS0 H;dsimp only at z ⊢;apply z.trans;rw [hs];simp only [numberA,numberOutside,Nat.reduceAdd,leafFive,cv4,cv3];decide +kernel
  · decide
  · decide
theorem row12x8:WholeRow 12 4 14 (ThreeBins 4 315315 4720716 1548):=by
  exact rowByCounts (n:=12) (k:=4) (N:=14) (j:=4869865) (l:=167714) (h:=1548) (s:=4554550) (a:=315315) (b:=4720716)
    (by decide) (by decide) (by decide +kernel) (by decide) row14Num0 row14Num1 row14Num2 row14Num3 (by decide) (by decide)
theorem allTwelveSpectra:
    WholeRow 6 3 7 (RowFormula 6 7 2192 22) ∧ WholeRow 7 3 10 (fun d=>if d=6 then 46 else 0) ∧
    WholeRow 8 3 9 (RowFormula 8 9 10579 37) ∧ WholeRow 9 3 10 (RowFormula 9 10 20266 46) ∧
    WholeRow 10 3 11 (RowFormula 10 11 36356 56) ∧ WholeRow 11 3 12 (RowFormula 11 12 61832 67) ∧
    WholeRow 8 4 10 (ThreeBins 4 4725 343140 526) ∧ WholeRow 10 4 12 (ThreeBins 4 51975 1439955 947) ∧
    WholeRow 9 4 14 (fun d=>if d=8 then 92 else 0) ∧ WholeRow 11 4 14 (fun d=>if d=8 then 92 else 0) ∧
    WholeRow 12 4 14 (ThreeBins 4 315315 4720716 1548) ∧ WholeRow 10 5 13 (ThreeBins 5 11475750 71606535 30538):=by
  obtain ⟨a,b,c,d,e,f,g,h⟩:=eightSpectra
  exact ⟨a,b,c,d,e,f,row8x8,row10x8,g,h,row12x8,diagonal10Row⟩
#print axioms allTwelveSpectra
end A5.Components

import A5TwoSlotFormula
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
def pathCoeff(m:Nat):Nat:=if m=2 then 0 else binom (m+3) 3*(ordinaryC m*3)-(if m=3 then 90 else 0)
def matchCoeff(m:Nat):Nat:=if m=2 then 15 else binom (m+4) 4*(ordinaryC m*3)
def paperS(N m:Nat):Nat:=numberA N (m+1)+binom N (m+3)*pathCoeff m+binom N (m+4)*matchCoeff m
theorem paperS0(H:Host V)(m:Nat)(hm:2≤m):countS (allGraphs H.all H.nd) (fun G=>InSlot H G (m+1))=paperS H.all.length m:=by
  by_cases a:m=2
  · subst m;simpa [paperS,pathCoeff,matchCoeff] using mTwoS0 H
  by_cases b:m=3
  · subst m
    have val:pathCoeff 3=150:=by simp only [pathCoeff,cv3];decide +kernel
    simpa only [paperS,Nat.reduceAdd,val,matchCoeff,numberOutside,if_neg (by decide : ¬3=2)] using mThreeS0 H
  · simpa [paperS,pathCoeff,matchCoeff,numberOutside,a,b] using largeS0 H m (by omega)
#print axioms paperS0
end A5.Components

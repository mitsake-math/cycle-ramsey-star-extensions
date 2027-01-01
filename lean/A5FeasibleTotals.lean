import A5BridgeSmallCard
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
theorem actualFeasibleTotal(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)(range:¬(n%2=1 ∧ n<3*k)):
    countS (allGraphs H.all H.nd) (fun G=>Feasible G n k)=lowNumber H.all.length k+bridgeNumber H.all.length k:=by
  let L:=allGraphs H.all H.nd;let P:=fun G=>graphRank G H.all<k;let J:=fun G=>graphRank G H.all=k ∧ HasBridge G
  have all:=countEq L (fun G=>Feasible G n k) (fun G=>P G ∨ J G) (fun G m=>by
    have sg:=((allGraphsIff H.nd G).mp m).1;change Feasible G n k ↔ P G ∨ J G;rw [rankFeasibility H sg hk hn ord range];apply or_congr _ Iff.rfl;change graphRank G H.all≤k-1 ↔ graphRank G H.all<k;omega)
  have dis:=countSplit L P J (fun G _ h y=>by have l:graphRank G H.all<k:=h;have e:=y.1;omega)
  rw [all,dis,show countS L P=lowNumber H.all.length k from lowCount H.nd k,show countS L J=bridgeNumber H.all.length k from bridgeCount H.nd k]
def referenceB:Nat→Nat
  | 1=>1|2=>0|3=>1|4=>10|5=>253|6=>11968|_=>0
def evalRank(w:Nat→Nat)(n r:Nat):Nat:=match n with
  | 0=>if r=0 then 1 else 0
  | j+1=>((List.range (j+1)).attach.map (fun i=>if i.val≤r then binom j i.val*w (i.val+1)*evalRank w (j-i.val) (r-i.val) else 0)).sum
termination_by n
decreasing_by omega
theorem evalRankStep(w:Nat→Nat)(j r:Nat):evalRank w (j+1) r=((List.range (j+1)).map (fun i=>if i≤r then binom j i*w (i+1)*evalRank w (j-i) (r-i) else 0)).sum:=by rw [evalRank];simp
theorem bridgeEval(w:Nat→Nat)(cap:Nat)(good:∀i,1≤i→i≤cap→ordinaryB i=w i)(N r:Nat)(bound:r+1≤cap):
    bRankG N r=evalRank w N r:=by
  induction N using Nat.strongRecOn generalizing r with
  | ind N ih=>
    cases N with
    | zero=>rw [bRankG,evalRank]
    | succ j=>
      rw [bRankGStep,evalRankStep];apply congrArg List.sum;apply List.map_inj_left.mpr;intro i _
      by_cases l:i≤r
      · rw [if_pos l,if_pos l,good (i+1) (by omega) (by omega),ih (j-i) (by omega) (r-i) (by omega)]
      · rw [if_neg l,if_neg l]
theorem bridgeEvalSmall(N r:Nat)(bound:r≤4):bRankG N r=evalRank referenceB N r:=by
  apply bridgeEval referenceB 5 _ N r (by omega);intro i lo hi
  have cases:i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5:=by omega
  rcases cases with e|e|e|e|e <;> subst i
  · exact bridgeSmall.1
  · exact bridgeSmall.2.1
  · exact bridgeSmall.2.2.1
  · exact bridgeSmall.2.2.2.1
  · exact bridgeSmall.2.2.2.2
def FeasibleCard(n k N count:Nat):Prop:=let H:=finiteHost N;countS (allGraphs H.all H.nd) (fun G=>Feasible G n k)=count
theorem feasibleFromValues {n k N b:Nat}(hk:3≤k)(hn:2*k≤n)(ord:N=CriticalSize n k)(range:¬(n%2=1 ∧ n<3*k))
    (bv:bRankG N k=evalRank referenceB N k)(value:lowNumber N k+(rankG N k-evalRank referenceB N k)=b):FeasibleCard n k N b:=by
  let H:=finiteHost N;have sz:H.all.length=N:=by simp [H,finiteHost]
  have z:=actualFeasibleTotal H hk hn (sz.trans ord) range
  rw [sz,bridgeNumber,bv] at z;exact z.trans value
#print axioms actualFeasibleTotal
end A5.Components

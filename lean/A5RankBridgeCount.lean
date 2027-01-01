import A5BridgeRankRecurrence
namespace A5.Components
variable {V:Type} [DecidableEq V]
noncomputable def bridgeNumber (N k:Nat):Nat:=rankG N k-bRankG N k
theorem bridgeCount{u:List V}(nd:u.Nodup)(k:Nat):
    countS (allGraphs u nd) (fun G=>graphRank G u=k ∧ HasBridge G)=bridgeNumber u.length k:=by
  classical
  let A:=allGraphs u nd;let P:=fun G=>graphRank G u=k
  let B:=fun G=>P G ∧ HasBridge G;let C:=fun G=>P G ∧ ¬HasBridge G
  have whole:countS A P=rankG u.length k:=by
    rw [←ordinaryRankCount nd k];unfold countS rankGraphs;apply congrArg List.length;apply List.filter_congr;intro G _;apply Bool.eq_iff_iff.mpr;simp [P]
  have no:countS A C=bRankG u.length k:=by
    rw [←bridgelessRankCount nd k];unfold countS bRankGraphs;apply congrArg List.length;apply List.filter_congr;intro G _;apply Bool.eq_iff_iff.mpr;simp [C,P]
  have e:=countEq A P (fun G=>B G ∨ C G) (fun G _=>by by_cases j:HasBridge G <;> simp [B,C,j])
  have d:=countSplit A B C (fun _ _ p q=>q.2 p.2)
  change countS A B=rankG u.length k-bRankG u.length k;omega
theorem twoDegreeCounts(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n<3*k)):
    let A:=allGraphs H.all H.nd
    let S:=countS A (fun G=>InSlot H G k)
    countS A (fun G=>DegreeEvent G n k k)=bridgeNumber H.all.length k-S ∧
      countS A (fun G=>DegreeEvent G n k (k+1))=lowNumber H.all.length k-topNumber H.all.length (k-1)+S:=by
  have p:=prescriptionTiers H hk hn ord range
  exact ⟨p.1.trans (congrArg (fun a=>a-_) (bridgeCount H.nd k)),p.2⟩
#print axioms bridgeCount
#print axioms twoDegreeCounts
end A5.Components

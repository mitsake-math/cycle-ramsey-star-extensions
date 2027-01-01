import A5DoubleFactorial
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
theorem maximalMatchingCount(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n<3*k)):
    countS (allGraphs H.all H.nd) (fun G=>Feasible G n k ∧ (supportKey H.all G).length=2*k) =
      binom H.all.length (2*k)*oddProduct k:=by
  classical
  let K:=subs H.all (2*k)
  let D:=fun X:{t//t∈K}=>perfects X.val ((subsSound X.property).1.nodup H.nd)
  let L:=K.attach.flatMap D
  let P:=fun G:Graph V=>Feasible G n k ∧ (supportKey H.all G).length=2*k
  let A:=(allGraphs H.all H.nd).filter (fun G=>@decide (P G) (Classical.propDecidable _))
  have key{X:{t//t∈K}}{G:Graph V}(m:G∈D X):supportKey H.all G=X.val:=by
    obtain ⟨sg,sp,_,no⟩:=(perfectsIff _ G).mp m
    have ag:G∈activeGraphs X.val:=(activeIff ((subsSound X.property).1.nodup H.nd) G).mpr ⟨sg,sp,no⟩
    exact (uniqueKey H.nd X.property ag).symm
  have nL:L.Nodup:=by
    refine List.pairwise_flatMap.mpr ⟨fun X _=>perfectsND _,?_⟩;apply (attachUnique (subsNodup H.nd (2*k))).imp
    intro X Y ne G m G' m' e;subst G';exact ne (Subtype.ext ((key m).symm.trans (key m')))
  have nA:A.Nodup:=(allGraphsSize H.nd).1.filter _
  have eq(G:Graph V):G∈L ↔ G∈A:=by
    constructor
    · intro m;obtain ⟨X,_,mx⟩:=List.mem_flatMap.mp m;obtain ⟨sg,_,mt,_⟩:=(perfectsIff _ G).mp mx
      have l: (supportKey H.all G).length=2*k:=(congrArg List.length (key mx)).trans (subsSound X.property).2
      have p:P G:=⟨maxMatchFeasible H hk hn ord range sg mt l,l⟩
      exact List.mem_filter.mpr ⟨(allGraphsIff H.nd G).mpr ⟨sg,fun x y _=>⟨H.full x,H.full y⟩⟩,@decide_eq_true _ (Classical.propDecidable _) p⟩
    · intro m;obtain ⟨g,p⟩:=List.mem_filter.mp m
      have gt:P G:=@of_decide_eq_true _ (Classical.propDecidable _) p
      obtain ⟨sg,_⟩:=(allGraphsIff H.nd G).mp g
      have mkey:supportKey H.all G∈K:=by
        have f:=subsFilter H.all (fun x=>decide (Active G x));change supportKey H.all G∈subs H.all (supportKey H.all G).length at f;rw [gt.2] at f;exact f
      let X:{t//t∈K}:=⟨supportKey H.all G,mkey⟩
      have mt:MatchingEdges G:=((feasibleSupport H hk hn ord range sg gt.1).2 gt.2).2
      have live(x:V):x∈X.val ↔ Active G x:=by simp [X,supportLive,H.full]
      have sp:Supported G X.val:=fun x y e=>⟨(live x).mpr ⟨y,e⟩,(live y).mpr ⟨x,sg.2 _ _ e⟩⟩
      exact List.mem_flatMap.mpr ⟨X,List.mem_attach ..,(perfectsIff _ G).mpr ⟨sg,sp,mt,fun x h=>(live x).mp h⟩⟩
  have l:A.length=L.length:=Nat.le_antisymm (size_le nA (fun x m=>(eq x).mpr m)) (size_le nL (fun x m=>(eq x).mp m))
  have cnt(X:{t//t∈K}):(D X).length=oddProduct k:=perfectCount k _ _ (subsSound X.property).2
  change A.length=_;rw [l];change (K.attach.flatMap D).length=_;rw [flatLen];simp only [cnt,cartConst,List.length_attach,K,subsCount]
#print axioms maximalMatchingCount
end A5.Components

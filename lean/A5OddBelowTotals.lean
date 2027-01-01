import A5DominantSupport
namespace A5.Components
theorem oddBelowFeasible {n k N b:Nat}(hk:3≤k)(hn:2*k≤n)(ord:N=CriticalSize n k)(odd:n%2=1)(sm:n<3*k)
    (num:1+pairsN N=b):FeasibleCard n k N b:=by
  classical
  let H:=finiteHost N;have sz:H.all.length=N:=by simp [H,finiteHost]
  let A:=(allGraphs H.all H.nd).filter (fun G=>@decide (Feasible G n k) (Classical.propDecidable _))
  let B:=SingleCount.graphs H.all
  have pos:0<H.all.length:=by rw [sz,ord,CriticalSize,if_pos odd];omega
  have eq(G:Graph (Fin N)):G∈A ↔ G∈B:=by
    rw [SingleCount.enumerates H pos];simp only [A,List.mem_filter,decide_eq_true_eq,allGraphsIff]
    constructor
    · rintro ⟨⟨sg,_⟩,ok⟩;exact ⟨sg,((HFS.mainUnconditional H sg hk hn (sz.trans ord)).1 ⟨odd,sm⟩).1.mp ok⟩
    · rintro ⟨sg,s⟩;exact ⟨⟨sg,fun x y _=>⟨H.full x,H.full y⟩⟩,((HFS.mainUnconditional H sg hk hn (sz.trans ord)).1 ⟨odd,sm⟩).1.mpr s⟩
  have na:A.Nodup:=(allGraphsSize H.nd).1.filter _
  have c:A.length=B.length:=Nat.le_antisymm (size_le na (fun x m=>(eq x).mp m)) (size_le (SingleCount.graphsND H.nd) (fun x m=>(eq x).mpr m))
  exact c.trans ((SingleCount.graphCount _).trans ((congrArg (fun a=>1+pairsN a) sz).trans num))
theorem oddThreeTotals:FeasibleCard 7 3 10 46 ∧ FeasibleCard 9 4 14 92 ∧ FeasibleCard 11 4 14 92:=by
  refine ⟨?_,?_,?_⟩
  all_goals exact oddBelowFeasible (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
#print axioms oddThreeTotals
end A5.Components

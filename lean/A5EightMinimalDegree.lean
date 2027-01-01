import A5Figure2
import A5TableAllSpectra
namespace A5.FiniteCheck
open Components TCount
theorem countExtSubset{A:Type}(L:List A)(nd:L.Nodup)(P Q:A→Prop)(sub:∀x,x∈L → P x → Q x)
    (eq:countS L P=countS L Q):∀x,x∈L → Q x → P x:=by
  classical
  let X:=L.filter (fun x=>decide (P x));let Y:=L.filter (fun x=>decide (Q x))
  have xy:X⊆Y:=by intro x m;obtain ⟨ml,p⟩:=List.mem_filter.mp m;exact List.mem_filter.mpr ⟨ml,decide_eq_true (sub x ml (of_decide_eq_true p))⟩
  have l:X.length=Y.length:=eq
  have p:=permSameLength (nd.filter _) xy l
  intro x ml q
  exact of_decide_eq_true (List.mem_filter.mp (p.mem_iff.mpr (List.mem_filter.mpr ⟨ml,decide_eq_true q⟩))).2
/-- On K₁₀ at (8,8), the entire lowest-degree bin is exactly four
independent edges (eight nonisolated vertices, each with one neighbour). -/
theorem fourMatchingOnly (G:Graph (Fin 10))(sg:Simple G):
    DegreeEvent G 8 4 4 ↔ MatchingEdges G ∧ (supportKey (finiteHost 10).all G).length=8:=by
  let H:=finiteHost 10
  have ord:H.all.length=CriticalSize 8 4:=by decide
  have rg:¬(8%2=1 ∧ 8<3*4):=by decide
  let P:=fun G:Graph (Fin 10)=>Feasible G 8 4 ∧ (supportKey H.all G).length=8
  let Q:=fun G:Graph (Fin 10)=>DegreeEvent G 8 4 4
  let L:=allGraphs H.all H.nd
  have sub:∀G,G∈L→P G→Q G:=by
    intro D dm t;exact ⟨t.1,fullMatchingDegree H (by decide) (by decide) ord rg ((allGraphsIff _ _).mp dm).1 t.1 t.2⟩
  have cnt:countS L P=4725:=by
    apply (maximalMatchingCount H (by decide) (by decide) ord rg).trans;decide +kernel
  have qcnt:countS L Q=4725:=row8x8 4
  have mem:G∈L:=(allGraphsIff ..).mpr ⟨sg,fun x y _=>⟨H.full x,H.full y⟩⟩
  constructor
  · intro q;have p:=countExtSubset L (allGraphsSize H.nd).1 P Q sub (cnt.trans qcnt.symm) G mem q
    exact ⟨((feasibleSupport H (by decide) (by decide) ord rg sg p.1).2 p.2).2,p.2⟩
  · rintro ⟨mt,len⟩;exact sub G mem ⟨maxMatchFeasible H (by decide) (by decide) ord rg sg mt len,len⟩
#print axioms fourMatchingOnly
end A5.FiniteCheck

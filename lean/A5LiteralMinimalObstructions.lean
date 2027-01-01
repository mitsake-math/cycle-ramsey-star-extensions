import A5PaperStructure
namespace A5.Components
variable {V:Type}[DecidableEq V]
theorem classesDropBridge(H:Host V){G:Graph V}(sg:Simple G){a b:V}(br:Bridge G a b):
    classes (dropEdge G a b) H.all=classes G H.all+1:=by
  let c:=classes G H.all
  let D:=dropEdge G a b
  have sd:=simpleDrop sg a b
  have low:c+1≤classes D H.all:=(wideClass H sd _).mp (gainOne br ((wideClass H sg c).mpr (Nat.le_refl _)))
  have cut:¬c+2≤classes D H.all:=by
    intro h;have g:Wide G (c+1):=lostAtMostOne ((wideClass H sd _).mpr h)
    have x:c+1≤c:=(wideClass H sg _).mp g;omega
  change classes D H.all=c+1;omega
theorem forestEdgeRank(H:Host V){G:Graph V}(sg:Simple G)(tree:Forest G):edgeCount G H.all=graphRank G H.all:=by
  classical
  generalize eq:edgeCount G H.all=m
  induction m using Nat.strongRecOn generalizing G with
  | ind m ih=>
    by_cases ex:∃x y,G x y
    · obtain ⟨x,y,e⟩:=ex;let D:=dropEdge G x y;have sd:=simpleDrop sg x y
      have dec:edgeCount G H.all=edgeCount D H.all+1:=Fib.deletedEdgeCost H sg e
      have fd:Forest D:=fun a b h=>bridgeSurvives (tree a b h.1) h
      have v:=ih (edgeCount D H.all) (by omega) sd fd rfl
      have cls:classes D H.all=classes G H.all+1:=classesDropBridge H sg (tree x y e)
      have bound:=classesLe sd H.all
      change classes D H.all≤H.all.length at bound
      have delta:H.all.length-classes D H.all+1=H.all.length-classes G H.all:=by rw [cls] at bound ⊢;omega
      exact eq.symm.trans (dec.trans ((congrArg (fun n=>n+1) v).trans delta))
    · have w:Wide G H.all.length:=⟨id,H.all,fun i j e=>False.elim (ex ⟨i,j,e⟩),H.nd,fun _ _ _ _ h=>h,Nat.le_refl _⟩
      have hi:=(wideClass H sg _).mp w
      have z:edgeCount G H.all=0:=emptyEdgeCount (fun x _ y _ h=>ex ⟨x,y,h⟩)
      unfold graphRank;omega
def MinimalInfeasible(F:Graph V)(n k:Nat):Prop:=¬Feasible F n k ∧ ∀a b,F a b→Feasible (dropEdge F a b) n k
theorem minimalPaper(H:Host V){F:Graph V}(sf:Simple F){n k:Nat}(hk:3≤k)(hn:2*k≤n)
    (ord:H.all.length=CriticalSize n k)(range:¬(n%2=1 ∧ n<3*k)):
    MinimalInfeasible F n k ↔ (Forest F ∧ edgeCount F H.all=k+1) ∨
      (graphRank F H.all=k ∧ ¬HasBridge F ∧ TwoCuts F):=by
  have size:H.all.length=(n-1)+(k-1):=by unfold CriticalSize at ord;split at ord <;>omega
  have field(G:Graph V)(sg:Simple G):Feasible G n k ↔ RankTest G (n-2):=((HFS.mainUnconditional H sg hk hn ord).2 range).1
  have red:MinimalInfeasible F n k ↔ Minimal F (n-2):=by
    unfold MinimalInfeasible Minimal;rw [field F sf]
    exact and_congr_right' (forall_congr' (fun a=>forall_congr' (fun b=>imp_congr_right (fun _=>field _ (simpleDrop sf a b)))))
  have zi:n-2=(n-3)+1:=by omega
  rw [red,zi,minimalCriterion H (by omega)]
  simp only [wideClass H sf]
  have bound:=classesLe sf H.all
  have eq:graphRank F H.all+classes F H.all=H.all.length:=Nat.sub_add_cancel bound
  constructor
  · rintro (⟨a,b,c⟩|⟨a,b,c,d⟩)
    · exact .inl ⟨c,by rw [forestEdgeRank H sf c];omega⟩
    · exact .inr ⟨by omega,c,d⟩
  · rintro (⟨c,e⟩|⟨e,c,d⟩)
    · rw [forestEdgeRank H sf c] at e;exact .inl ⟨by omega,by omega,c⟩
    · exact .inr ⟨by omega,by omega,c,d⟩
#print axioms forestEdgeRank
#print axioms minimalPaper
end A5.Components


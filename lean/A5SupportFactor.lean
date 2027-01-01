import A5LeafInclusion
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
noncomputable def activeWhere(P:Graph V→Prop)(X:List V):List (Graph V):=by
  classical exact (activeGraphs X).filter (fun G=>decide (P G))
theorem activeWhereIff(P:Graph V→Prop)(X:List V)(nd:X.Nodup)(G:Graph V):
    G∈activeWhere P X ↔ Simple G ∧ Supported G X ∧ NoIsolates G X ∧ P G:=by
  classical simp [activeWhere,activeIff nd G,and_assoc]
theorem countSupportFactor(H:Host V)(k cap:Nat)(P:Graph V→Prop)
    (size:∀G,Simple G→P G→(supportKey H.all G).length=k)
    (cell:∀X,X∈subs H.all k→(activeWhere P X).length=cap):
    countS (allGraphs H.all H.nd) P=binom H.all.length k*cap:=by
  classical
  let S:=subs H.all k;let F:=S.flatMap (activeWhere P)
  have forget{G:Graph V}{X:List V}(m:G∈activeWhere P X):G∈activeGraphs X:=(List.mem_filter.mp m).1
  have nn:F.Nodup:=by
    apply List.pairwise_flatMap.mpr;refine ⟨fun X _=>(activeND X).filter _,?_⟩;apply (subsNodup H.nd k).imp_of_mem
    intro X Y x y ne G g D d eq;subst D;exact ne ((uniqueKey H.nd x (forget g)).trans (uniqueKey H.nd y (forget d)).symm)
  have card:F.length=binom H.all.length k*cap:=by
    rw [show F=S.flatMap (activeWhere P) from rfl,flatLen]
    have eq:S.map (fun X=>(activeWhere P X).length)=S.map (fun _=>cap):=List.map_inj_left.mpr (fun x m=>cell x m)
    rw [eq,cartConst,subsCount]
  apply Eq.trans _ card;apply countByEnumeration _ (allGraphsSize _).1 _ F nn
  intro G;constructor
  · intro m;obtain ⟨X,mx,g⟩:=List.mem_flatMap.mp m
    obtain ⟨sg,_,_,p⟩:=(activeWhereIff P X ((subsSound mx).1.nodup H.nd) G).mp g
    exact ⟨(allGraphsIff H.nd G).mpr ⟨sg,fun x y _=>⟨H.full x,H.full y⟩⟩,p⟩
  · rintro ⟨g,p⟩;obtain ⟨sg,_⟩:=(allGraphsIff H.nd G).mp g
    let X:=supportKey H.all G
    have len:X.length=k:=size G sg p
    have key:X∈S:=by change X∈subs H.all k;rw [←len];exact subsFilter H.all (fun x=>@decide (Active G x) (Classical.propDecidable _))
    have m(x:V):x∈X ↔ Active G x:=by simp [X,supportLive,H.full]
    apply List.mem_flatMap.mpr;refine ⟨X,key,(activeWhereIff P X ((subsSound key).1.nodup H.nd) G).mpr ?_⟩
    exact ⟨sg,fun x y e=>⟨(m _).mpr ⟨_,e⟩,(m _).mpr ⟨_,sg.2 _ _ e⟩⟩,fun x mx=>(m x).mp mx,p⟩
theorem connectedNoIsolated{G:Graph V}(sg:Simple G){X:List V}(nd:X.Nodup)(len:2≤X.length)(con:ConnectedOn G X):NoIsolates G X:=by
  classical
  intro x mx
  apply Classical.byContradiction;intro nol
  have ext:∃y,y∈X ∧ y≠x:=by
    apply Classical.byContradiction;intro no
    have sub:X⊆[x]:=by intro y my;by_cases e:y=x;simp [e];exact False.elim (no ⟨y,my,e⟩)
    have n:=size_le nd sub;change X.length≤1 at n;omega
  obtain ⟨y,my,yx⟩:=ext
  let f:=fun i=>if i=x then x else y
  have inv:Invariant G f:=by
    intro a b e;have ax:a≠x:=fun v=>nol ⟨b,v ▸ e⟩;have bx:b≠x:=fun v=>nol ⟨a,v ▸ sg.2 _ _ e⟩;simp [f,ax,bx]
  exact yx (by simpa [f,yx] using (con f inv x y mx my).symm)
#print axioms countSupportFactor
#print axioms connectedNoIsolated
end A5.Components

import A5BridgeBranchSplit
namespace A5.BridgeTree
open Components TCount
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
theorem addGeometry {Y X:List V}(_sub:X⊆Y){C:Graph V}(su:Supported C X){K:List V}{R:Marks V}
    (q:Marked K (rest Y X) R)(y u:V):
    SplitRegion (addMark C y u R).1 X (rest Y X) ∧
    OnSet (addMark C y u R).1 X=C ∧ OnSet (addMark C y u R).1 (rest Y X)=R.1:=by
  exact ⟨fun x z e=>e.elim (fun p=>.inl (su _ _ p)) (fun p=>.inr (q.supp _ _ p)),
    projectJoin su q.supp (fun _ x k=>(restIff.mp k).2 x)⟩
theorem addValid{Y X:List V}(sub:X⊆Y){C:Graph V}(sc:Simple C)(su:Supported C X)(co:ConnectedOn C X)
    {K:List V}{R:Marks V}(q:Marked K (rest Y X) R){y u:V}(ym:y∈X)(um:u∈K):Marked K Y (addMark C y u R):=by
  let m:=addMark C y u R
  obtain ⟨sp,_,proj⟩:=addGeometry sub su q y u
  have off(x:V)(xm:x∈X)(zm:x∈rest Y X):False:=(restIff.mp zm).2 xm
  have cl:=splitClosed off sp
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro x;exact fun e=>e.elim (sc.1 x) (q.simple.1 x)
  · intro x z e;exact e.elim (fun c=>.inl (sc.2 _ _ c)) (fun a=>.inr (q.simple.2 _ _ a))
  · intro x z e;rcases sp _ _ e with h|h
    · exact ⟨sub h.1,sub h.2⟩
    · exact ⟨(restIff.mp h.1).1,(restIff.mp h.2).1⟩
  · intro x v;rintro (⟨rfl,rfl⟩|f)
    · exact ⟨sub ym,um⟩
    · exact ⟨(restIff.mp (q.cross _ _ f).1).1,(q.cross _ _ f).2⟩
  · intro x hx;by_cases xm:x∈X
    · exact ⟨y,u,.inl ⟨rfl,rfl⟩,walkMap (fun _ _ e=>.inl e) ((connectedIff sc _).mp co x y xm ym)⟩
    · obtain ⟨a,v,e,w⟩:=q.exists_mark _ (restIff.mpr ⟨hx,xm⟩)
      exact ⟨a,v,.inr e,walkMap (fun _ _ g=>.inr g) w⟩
  · intro a b i j e f w
    rcases e with ⟨rfl,rfl⟩|e <;> rcases f with ⟨rfl,rfl⟩|f
    · exact ⟨rfl,rfl⟩
    · exact False.elim (off _ (walkCut ym cl.1 w).1 (q.cross _ _ f).1)
    · exact False.elim (off _ ym (walkCut (q.cross _ _ e).1 cl.2 w).1)
    · have path:Walk (OnSet m.1 (rest Y X)) a b:=(walkCut (q.cross _ _ e).1 cl.2 w).2
      rw [show OnSet m.1 (rest Y X)=R.1 from proj] at path;exact q.uniq a b i j e f path
theorem addRecovers{Y X:List V}(sub:X⊆Y){C:Graph V}(su:Supported C X)
    {K:List V}{R:Marks V}(q:Marked K (rest Y X) R){y u:V}(ym:y∈X):
    subMark (addMark C y u R) (rest Y X)=R ∧
    ∀a v,a∈X → (addMark C y u R).2 a v → a=y ∧ v=u:=by
  refine ⟨Prod.ext (addGeometry sub su q y u).2.2 ?_,?_⟩
  · funext a v;apply propext;constructor
    · rintro ⟨z,(⟨rfl,rfl⟩|m)⟩
      · exact False.elim ((restIff.mp z).2 ym)
      · exact m
    · exact fun m=>⟨(q.cross _ _ m).1,.inr m⟩
  · intro a v am e;exact e.resolve_right (fun m=>(restIff.mp (q.cross _ _ m).1).2 am)
theorem addKey {t:V}{l K:List V}(nd:(t::l).Nodup)(A:Key t l){C:Graph V}(sc:Simple C)
    (su:Supported C A.val)(co:ConnectedOn C A.val){R:Marks V}(q:Marked K (rest (t::l) A.val) R)(y u:V):
    reach (addMark C y u R).1 t (t::l)=A.val:=by
  classical
  have tr:=(anchoredSize (valid A)).2.1
  have sp:=(addGeometry (incl A) su q y u).1
  have cl:=(splitClosed (fun x m z=>(restIff.mp z).2 m) sp).1
  rw [←anchoredCanonical nd (valid A)]
  unfold reach;apply List.filter_congr;intro x _;apply decide_eq_decide.mpr
  exact ⟨fun w=>(walkCut tr cl w).1,fun xm=>walkMap (fun _ _ e=>.inl e) ((connectedIff sc _).mp co t x tr xm)⟩
#print axioms addValid
#print axioms addRecovers
#print axioms addKey
end A5.BridgeTree

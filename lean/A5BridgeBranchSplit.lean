import A5BridgeMarkedAssembly
namespace A5.BridgeTree
open Components TCount
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
noncomputable def reach (C:Graph V)(t:V)(Y:List V):List V:=by classical exact Y.filter fun x=>decide (Walk C t x)
theorem memReach(C:Graph V)(t x:V)(Y:List V):x∈reach C t Y ↔ x∈Y ∧ Walk C t x:=by classical simp [reach]
theorem reachKey(C:Graph V)(t:V)(l:List V):reach C t (t::l)∈keysOf t l:=by
  classical
  have eq:reach C t (t::l)=t::l.filter (fun x=>decide (Walk C t x)):=by simp [reach,Walk.refl]
  apply keyIff.mpr;simp only [eq,List.length_cons,Nat.add_sub_cancel]
  exact List.mem_map.mpr ⟨_,subsFilter l _,rfl⟩
def subMark(m:Marks V)(S:List V):Marks V:=(OnSet m.1 S,fun x y=>x∈S ∧ m.2 x y)
def addMark(C:Graph V)(y u:V)(R:Marks V):Marks V:=(JoinG C R.1,fun x v=>(x=y ∧ v=u) ∨ R.2 x v)
theorem splitGeometry{m:Marks V}{K Y:List V}(hm:Marked K Y m){t:V}(tm:t∈Y):
    let X:=reach m.1 t Y
    let Z:=rest Y X
    ClosedRegion m.1 X ∧ ClosedRegion m.1 Z ∧ SplitRegion m.1 X Z ∧ ConnectedOn (OnSet m.1 X) X:=by
  let X:=reach m.1 t Y
  let Z:=rest Y X
  have cx:ClosedRegion m.1 X:=fun x y q e=>(memReach ..).mpr ⟨(hm.supp _ _ e).2,.step ((memReach ..).mp q).2 e⟩
  have cz:ClosedRegion m.1 Z:=by
    intro x y mx e;exact restIff.mpr ⟨(hm.supp _ _ e).2,fun my=>(restIff.mp mx).2 (cx _ _ my (hm.simple.2 _ _ e))⟩
  refine ⟨cx,cz,?_,?_⟩
  · intro x y e;by_cases xx:x∈X
    · exact .inl ⟨xx,cx _ _ xx e⟩
    · have xz:x∈Z:=restIff.mpr ⟨(hm.supp _ _ e).1,xx⟩;exact .inr ⟨xz,cz _ _ xz e⟩
  · apply (connectedIff (simpleOnSet hm.simple _) _).mpr
    have rt:t∈X:=(memReach ..).mpr ⟨tm,.refl⟩
    have ap(x:V)(h:x∈X):Walk (OnSet m.1 X) t x:=(walkCut rt cx ((memReach ..).mp h).2).2
    exact fun x y mx my=>((ap x mx).flip (simpleOnSet hm.simple X)).concat (ap y my)
theorem subMarked{m:Marks V}{K Y Z:List V}(hm:Marked K Y m)(sub:Z⊆Y)(closed:ClosedRegion m.1 Z):
    Marked K Z (subMark m Z):=by
  refine ⟨simpleOnSet hm.simple _,fun _ _ e=>⟨e.1,e.2.1⟩,fun _ _ e=>⟨e.1,(hm.cross _ _ e.2).2⟩,?_,?_⟩
  · intro x xm;obtain ⟨a,u,e,w⟩:=hm.exists_mark _ (sub xm)
    have h:=walkCut xm closed w;exact ⟨a,u,⟨h.1,e⟩,h.2⟩
  · intro a b u v e f w;exact hm.uniq _ _ _ _ e.2 f.2 (walkMap (fun _ _ z=>z.2.2) w)
theorem splitMarks{m:Marks V}{K Y:List V}(hm:Marked K Y m){t:V}(tm:t∈Y):
    let X:=reach m.1 t Y
    let Z:=rest Y X
    ∃y u,y∈X ∧ u∈K ∧ ConnectedOn (OnSet m.1 X) X ∧ Marked K Z (subMark m Z) ∧
      addMark (OnSet m.1 X) y u (subMark m Z)=m:=by
  let X:=reach m.1 t Y;let Z:=rest Y X
  obtain ⟨_,cz,sp,conn⟩:=splitGeometry hm tm
  obtain ⟨y,u,e,w⟩:=hm.exists_mark _ tm
  have ym:y∈X:=(memReach ..).mpr ⟨(hm.cross _ _ e).1,w⟩
  refine ⟨y,u,ym,(hm.cross _ _ e).2,conn,subMarked hm (fun _ h=>(restIff.mp h).1) cz,?_⟩
  apply Prod.ext;exact joinSides sp
  funext x v;apply propext;constructor
  · rintro (⟨rfl,rfl⟩|z);exact e;exact z.2
  · intro ex;by_cases xm:x∈X
    · have path:=((memReach ..).mp xm).2.flip hm.simple
      exact .inl (hm.uniq x y v u ex e (path.concat w))
    · exact .inr ⟨restIff.mpr ⟨(hm.cross _ _ ex).1,xm⟩,ex⟩
#print axioms splitGeometry
#print axioms splitMarks
end A5.BridgeTree

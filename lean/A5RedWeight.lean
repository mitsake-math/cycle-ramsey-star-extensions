import A5RedMerge
import A5CycleAverages
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem edgeLocal {l:List V}{G D:Graph V}(eq:∀x y,x∈l→y∈l→(G x y ↔ D x y)):edgeCount G l=edgeCount D l:=by
  classical
  rw [←countEdgeKeys l G,←countEdgeKeys l D];apply congrArg List.length;apply List.filter_congr
  intro z m;obtain ⟨x,y⟩:=keyMem m;exact decide_eq_decide.mpr (eq _ _ x y)
omit [DecidableEq V] in
theorem Tmpl.wildSimple {u:List V}(T:Tmpl u):Simple T.wild:=
  ⟨fun _ e=>T.sr.1 _ e.1,fun _ _ e=>⟨T.sr.2 _ _ e.1,T.sb.2 _ _ e.2⟩⟩
noncomputable def wt {u:List V}(w:Nat)(t:Tmpl u):Nat:=w^edgeCount t.wild u
omit [DecidableEq V] in
theorem restrictCount {u:List V}(t:Tmpl u){X:List V}(sub:X⊆u):edgeCount (t.restrict X sub).wild X=edgeCount t.wild X:=by
  apply edgeLocal;intro x y mx my;exact ⟨fun h=>⟨h.1.2.2,h.2.2.2⟩,fun h=>⟨⟨mx,my,h.1⟩,mx,my,h.2⟩⟩
theorem joinCount {u X:List V}(inc:X⊆u)(canon:u.filter (fun x=>decide (x∈X))=X)
    (l:Tmpl X)(r:Tmpl (rest u X)):edgeCount (join inc l r).wild u=edgeCount l.wild X+edgeCount r.wild (rest u X):=by
  let Y:=rest u X;let g:=join inc l r
  have p:(X++Y).Perm u:=by
    have h:=List.filter_append_perm (fun x=>decide (x∈X)) u
    rw [canon] at h
    simpa [Y,rest] using h
  have lEq:=leftInverse inc l r;have rEq:=rightInverse inc l r
  have l' :edgeCount g.wild X=edgeCount l.wild X:=(restrictCount g inc).symm.trans (congrArg (fun t:Tmpl X=>edgeCount t.wild X) lEq)
  have r' :edgeCount g.wild Y=edgeCount r.wild Y:=(restrictCount g (fun _ h=>(restIff.mp h).1)).symm.trans (congrArg (fun t:Tmpl Y=>edgeCount t.wild Y) rEq)
  have no(x:V)(mx:x∈X):degOn g.wild x Y=0:=by
    unfold degOn;have z:Y.filter (flagEdge g.wild x)=[]:=by
      apply List.filter_eq_nil_iff.mpr
      intro y my;have imp:¬g.wild x y:=by
        intro e;rcases e.1 with h|h
        · exact (restIff.mp my).2 (l.lr _ _ h).2
        · exact (restIff.mp (r.lr _ _ h).1).2 mx
      simp [flagEdge,imp]
    rw [z];rfl
  have sum:=sumConstantLe X (fun t=>degOn g.wild t Y) 0 (by intro t mt;change degOn g.wild t Y≤0;rw [no t mt];exact Nat.le_refl _)
  have part:edgeCount g.wild u=edgeCount g.wild X+edgeCount g.wild Y+sumOn X (fun t=>degOn g.wild t Y):=
    (edgesPerm _ g.wildSimple p).symm.trans (edgesAppend ..)
  change edgeCount g.wild u=edgeCount l.wild X+edgeCount r.wild Y;omega
theorem joinWeight {u X:List V}(inc:X⊆u)(canon:u.filter (fun x=>decide (x∈X))=X)
    (l:Tmpl X)(r:Tmpl (rest u X))(w:Nat):wt w (join inc l r)=wt w l*wt w r:=by
  unfold wt;rw [joinCount inc canon,Nat.pow_add]
theorem joinedKey {a:V}{u X:List V}(inc:X⊆u)(canon:u.filter (fun x=>decide (x∈X))=X)(ma:a∈X)
    (l:Tmpl X)(r:Tmpl (rest u X))(conn:∀x,x∈X → Walk l.red a x):blockOf (join inc l r) a=X:=by
  classical
  let t:=join inc l r
  have reach(x:V)(mx:x∈X):Walk (OnSet t.red X) a x:=walkMap (fun i j e=>⟨(l.lr _ _ e).1,(l.lr _ _ e).2,.inl e⟩) (conn x mx)
  have closed (x y:V)(m:x∈X)(h:t.red x y):y∈X:=by
    rcases h with e|e;exact (l.lr _ _ e).2;exact False.elim ((restIff.mp (r.lr _ _ e).1).2 m)
  have eq:=blockCharacterized t (inc ma) X ma inc reach closed
  change u.filter (fun x=>decide (Walk t.red a x))=X
  rw [←canon];apply List.filter_congr;intro x mx
  have e:Walk t.red a x↔x∈X:=by rw [eq x,blockMem];simp [mx]
  exact decide_eq_decide.mpr e
#print axioms joinWeight
#print axioms joinedKey
end A5.Components

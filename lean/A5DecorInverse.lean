import A5Decorated
namespace A5.Components
open TCount ColourWords CrossRows
variable {V:Type} [DecidableEq V]
theorem paintOutside {X roots:List V}{m:CrossRows.Mark V}(ok:m∈choices roots X.length){x:V}(out:x∉X)(r:V):
    paint X m x r=.blue:=Classical.byContradiction (fun h=>out (paintSupported ok x r h).1)
theorem glueRecoverLeft {roots u X:List V}(inc:X⊆u)(L:Tmpl X)(m:CrossRows.Mark V)(ok:m∈choices roots X.length)(R:Decor roots (rest u X)):
    limited (glue inc L m ok R).g X=paint X m:=by
  funext x r;by_cases loc:x∈X
  · simp [glue,limited,paste,loc]
  · simp [limited,loc,paintOutside ok loc r]
theorem glueRecoverRight {roots u X:List V}(inc:X⊆u)(L:Tmpl X)(m:CrossRows.Mark V)(ok:m∈choices roots X.length)(R:Decor roots (rest u X)):
    (glue inc L m ok R).restr (rest u X) (fun _ z=>(restIff.mp z).1)=R:=by
  apply Decor.ext (rightInverse inc L R.t);funext x r
  by_cases my:x∈rest u X
  · have nx:=(restIff.mp my).2;simp [glue,Decor.restr,limited,paste,my,nx]
  · have z:R.g x r=.blue:=Classical.byContradiction (fun e=>my (R.support _ _ e).1);simp [Decor.restr,limited,my,z]
theorem glueInject {roots u X:List V}(inc:X⊆u)(nd:X.Nodup)(L M:Tmpl X)(p q:CrossRows.Mark V)
    (hp:p∈choices roots X.length)(hq:q∈choices roots X.length)(A B:Decor roots (rest u X))(eq:glue inc L p hp A=glue inc M q hq B):
    L=M ∧ p=q ∧ A=B:=by
  have t:=congrArg (fun d:Decor roots u=>d.t.restrict X inc) eq
  have g:=congrArg (fun d:Decor roots u=>limited d.g X) eq
  have r:=congrArg (fun d:Decor roots u=>d.restr (rest u X) (fun _ z=>(restIff.mp z).1)) eq
  exact ⟨(leftInverse inc L A.t).symm.trans (t.trans (leftInverse inc M B.t)),paintInj nd hp hq ((glueRecoverLeft inc L p hp A).symm.trans (g.trans (glueRecoverLeft inc M q hq B))),(glueRecoverRight inc L p hp A).symm.trans (r.trans (glueRecoverRight inc M q hq B))⟩
theorem localExclusive {a:V}{l roots:List V}(d:Decor roots (a::l)):exclusive (limited d.g (blockOf d.t a)):=by
  intro x y i j hx hy
  have ag(v r:V)(h:limited d.g (blockOf d.t a) v r≠.blue):v∈blockOf d.t a ∧ d.g v r≠.blue:=by
    by_cases m:v∈blockOf d.t a
    · exact ⟨m,by simpa [limited,m] using h⟩
    · exact False.elim (h (by simp [limited,m]))
  obtain ⟨mx,cx⟩:=ag _ _ hx;obtain ⟨my,cy⟩:=ag _ _ hy
  exact d.compatible _ _ _ _ cx cy (((blockMem _ _ _).mp mx).2.flip d.t.sr|>.concat ((blockMem _ _ _).mp my).2)
theorem splitMark {a:V}{l roots:List V}(d:Decor roots (a::l)):
    ∃m,∃h:m∈choices roots (blockOf d.t a).length,glue (take d.t).incl (take d.t).left m h (d.restr (rest (a::l) (blockOf d.t a)) (fun _ z=>(restIff.mp z).1))=d:=by
  let X:=blockOf d.t a;let g:=limited d.g X
  have sup:supported roots X g:=by
    intro x r h;by_cases mx:x∈X
    · have c:d.g x r≠.blue:=by simpa [g,limited,mx] using h
      exact ⟨mx,(d.support _ _ c).2⟩
    · exact False.elim (h (by simp [g,limited,mx]))
  obtain ⟨m,ok,eq⟩:=encodeRow g sup (localExclusive d)
  refine ⟨m,ok,Decor.ext (combineTake d.t) ?_⟩
  funext x r;change paste X (paint X m) (limited d.g (rest (a::l) X)) x r=d.g x r
  rw [eq];by_cases mx:x∈X
  · simp [paste,g,limited,mx]
  · by_cases mu:x∈a::l
    · have my:=restIff.mpr (And.intro mu mx);simp [paste,limited,mx,my]
    · have my:x∉rest (a::l) X:=fun h=>mu (restIff.mp h).1
      have z:d.g x r=.blue:=Classical.byContradiction (fun h=>mu (d.support _ _ h).1)
      simp [paste,limited,mx,my,z]
#print axioms glueInject
#print axioms splitMark
end A5.Components

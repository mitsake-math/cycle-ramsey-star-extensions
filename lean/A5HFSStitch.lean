import A5HFSExterior
namespace A5.HFS
variable {V:Type} [DecidableEq V]
def stitch {G:Graph V}{L:Nat}(c:Cycle G L)(a b t:V):Prop:=
  (G a t ∧ G b (c.next t)) ∨ (G b t ∧ G a (c.next t))
omit [DecidableEq V] in
theorem rimDegree {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(f:RimFrame G U n):
    degOn G f.a U=1+degOn G f.a f.c.s ∧ degOn G f.b U=1+degOn G f.b f.c.s:=by
  have da:=degPerm G f.a f.part;have db:=degPerm G f.b f.part
  rw [degCons,degCons] at da db;have ga:=f.ab;have gb:=sg.2 _ _ ga
  simpa [flagEdge,sg.1,ga,gb] using And.intro da.symm db.symm
theorem someStitch {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(f:RimFrame G U n)
    (ban:¬Nonempty (Cycle G (n-1))):∃t,t∈f.c.s ∧ stitch f.c f.a f.b t:=by
  apply Classical.byContradiction;intro none
  obtain ⟨aa,bb,ab,ba,_⟩:=outsideRules sg big f ban
  have rule (t:V)(m:t∈f.c.s):¬stitch f.c f.a f.b t:=fun h=>none ⟨t,m,h⟩
  have win(t:V)(m:t∈f.c.s):cycleWindow f.c.next (marks G f.a f.b) 3 t≤2:=by
    apply localWindow3 f.c f.a f.b aa bb _ _ t m
    · intro x mx d lo hi a b;rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
      · exact rule x mx (.inl ⟨a,b⟩)
      · exact ab x mx a b
    · intro x mx d lo hi a b;rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
      · exact rule x mx (.inr ⟨a,b⟩)
      · exact ba x mx a b
  have h:=windowDegreeBound f.c f.a f.b 3 2 win
  obtain ⟨da,db⟩:=rimDegree sg f;have s:=f.large;omega
theorem stitchHamiltonian {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(f:RimFrame G U n)
    (ban:¬Nonempty (Cycle G (n-1))):Nonempty (Cycle G n):=by
  obtain ⟨t,m,z⟩:=someStitch sg big f ban
  have ins (a b:V)(ne:a≠b)(oa:a∉f.c.s)(ob:b∉f.c.s)(e:G a b)(p:G a t)(q:G b (f.c.next t)):Nonempty (Cycle G n):=by
    have h:=replaceArc f.c m (d:=1) (by decide) (by omega) [a,b] (by simp [ne])
      (by intro v mv;simp at mv;rcases mv with rfl|rfl;exact oa;exact ob) (show Chain G t [a,b] (f.c.next t) from ⟨sg.2 _ _ p,e,q⟩)
      (by simp <;> omega)
    simpa [show n-2-1+1+2=n by omega] using h
  rcases z with ⟨p,q⟩|⟨p,q⟩
  · exact ins _ _ f.ne f.oa f.ob f.ab p q
  · exact ins _ _ (Ne.symm f.ne) f.ob f.oa (sg.2 _ _ f.ab) p q
#print axioms stitchHamiltonian
end A5.HFS

import A5OrdinaryCatalogBasis
namespace A5
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem pruneAdjoin {G D:Graph V}{a b:List V}(old:∀x y,G x y→D x y)(l:a⊆b):
    ∀x y,adjoin G a x y→adjoin D b x y:=by
  intro x y;cases x <;> cases y
  · exact id
  · exact fun m=>l m
  · exact fun m=>l m
  · exact old _ _
omit [DecidableEq V] in
theorem noCyclePrune{G D:Graph V}{a b:List V}(old:∀x y,G x y→D x y)(l:a⊆b){n:Nat}
    (no:¬Nonempty (Cycle (adjoin D b) n)):¬Nonempty (Cycle (adjoin G a) n):=by
  rintro ⟨c⟩;exact no ⟨{c with edge:=fun x mx=>pruneAdjoin old l _ _ (c.edge x mx)}⟩
theorem attainSubdegree{F:Graph V}{n s d t:Nat}(a:Attains F n s d)(le:t≤d):Attains F n s t:=by
  obtain ⟨R,B,r,b,sr,sb,cov,wi,nd,len,nr,nb⟩:=a
  let u:=r.take t;let v:=b.take (t-r.length)
  have ru:u.Sublist r:=List.take_sublist ..;have bv:v.Sublist b:=List.take_sublist ..
  refine ⟨R,B,u,v,sr,sb,cov,wi,(ru.append bv).nodup nd,?_,noCyclePrune (fun _ _=>id) ru.subset nr,noCyclePrune (fun _ _=>id) bv.subset nb⟩
  simp only [u,v,List.length_append,List.length_take] at *;omega
theorem degreesThroughMaximum{F:Graph V}{n s d:Nat}(h:Maximum F n s d)(t:Nat):
    Attains F n s t ↔ t≤d:=⟨h.2 _ ,attainSubdegree h.1⟩
/-- The red graph is nested; the two ordinary completions use exactly the same new star. -/
def NestedEndpoints(F:Graph V)(n s d:Nat):Prop:=
  ∃(L U:Graph V)(r b:List V),Simple L ∧ Simple U ∧ (∀x y,L x y→U x y) ∧ (∀x y,F x y ↔ U x y ∧ ¬L x y) ∧
    (r++b).Nodup ∧ (r++b).length=d ∧
    ¬Nonempty (Cycle (adjoin L r) n) ∧ ¬Nonempty (Cycle (adjoin (ComplementGraph L) b) s) ∧
    ¬Nonempty (Cycle (adjoin U r) n) ∧ ¬Nonempty (Cycle (adjoin (ComplementGraph U) b) s)
omit [DecidableEq V] in
theorem complementInvol{G:Graph V}(sg:Simple G):ComplementGraph (ComplementGraph G)=G:=by
  funext x y;apply propext;constructor
  · rintro ⟨ne,n⟩;exact Classical.byContradiction (fun h=>n ⟨ne,h⟩)
  · intro h;exact ⟨fun eq=>sg.1 x (eq ▸ h),fun c=>c.2 h⟩
theorem nestedEndpointsIff(F:Graph V)(n s d:Nat):NestedEndpoints F n s d ↔ Attains F n s d:=by
  classical
  constructor
  · rintro ⟨L,U,r,b,sl,su,lu,exactE,nd,len,_,nb,nr,_⟩
    refine ⟨U,ComplementGraph L,r,b,su,(FiniteCheck.plainOld sl).2.1,?_,?_,nd,len,nr,nb⟩
    · intro x y ne;exact (Classical.em (L x y)).elim (fun e=>.inl (lu _ _ e)) (fun e=>.inr ⟨ne,e⟩)
    · intro x y;rw [exactE];exact ⟨fun h=>⟨h.1,fun eq=>su.1 x (eq ▸ h.1),h.2⟩,fun h=>⟨h.1,h.2.2⟩⟩
  · rintro ⟨R,B,r,b,sr,sb,cov,wi,nd,len,nr,nb⟩
    have lr:∀x y,ComplementGraph B x y→R x y:=fun x y e=>(cov x y e.1).resolve_right e.2
    have ub:∀x y,ComplementGraph R x y→B x y:=fun x y e=>(cov x y e.1).resolve_left e.2
    refine ⟨ComplementGraph B,R,r,b,(FiniteCheck.plainOld sb).2.1,sr,lr,?_,nd,len,noCyclePrune lr (fun _ m=>m) nr,?_,nr,noCyclePrune ub (fun _ m=>m) nb⟩
    · intro x y;rw [wi];constructor
      · rintro ⟨re,be⟩;exact ⟨re,fun o=>o.2 be⟩
      · rintro ⟨re,no⟩;exact ⟨re,Classical.byContradiction (fun h=>no ⟨fun eq=>sr.1 x (eq ▸ re),h⟩)⟩
    · rwa [complementInvol sb]
#print axioms attainSubdegree
#print axioms degreesThroughMaximum
#print axioms nestedEndpointsIff
end A5


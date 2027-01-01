import A5LowExterior
namespace A5
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem degreeInduced {G : Graph V} {u : List V} {x : V} (mx:x∈u) : degOn (OnSet G u) x u=degOn G x u := by
  apply congrArg List.length;apply List.filter_congr
  intro a ma;simp [flagEdge,OnSet,mx,ma]

omit [DecidableEq V] in
theorem simpleOnSet {G : Graph V} (s : Simple G) (u : List V) : Simple (OnSet G u) :=
  ⟨fun x e=>s.1 x e.2.2,fun _ _ e=>⟨e.2.1,e.1,s.2 _ _ e.2.2⟩⟩

/-- Brandt 1997, Lemma 1, in induced-list form. For EACH longest proper
cycle there is a vertex off that very cycle of degree at most (N-1)/2.
No Bondy edge bound, Dirac theorem, or pancyclicity input is used. -/
theorem brandtLowOutside {G : Graph V} (sg : Simple G) {U : List V} (nu : U.Nodup) {L : Nat}
    (c : Cycle (OnSet G U) L) (big : 3≤L) (proper : L<U.length) (maxi : MaxCycleAt (OnSet G U) L) :
    ∃x,x∈U ∧ x∉c.s ∧ 2*degOn G x U<U.length := by
  have ban : NoLarge G U (L+1) := fun n lo=>maxi n (by omega)
  obtain ⟨D,sd,sub,none,sat⟩:=maximalLowDegreeList U nu sg (by omega : 3≤L+1) ban
  let B:=OnSet D U
  let d : Cycle B L:=⟨c.s,c.nd,c.len,c.next,c.prev,c.inside,c.inv,c.diff,fun x m=>
      ⟨(c.edge x m).1,(c.edge x m).2.1,sub _ _ (c.edge x m).2.2⟩,c.cut⟩
  obtain ⟨X,nx,p,off⟩:=relativeOutside nu c.nd (fun x m=>(c.edge x m).1)
  have ln:=p.length_eq;rw [List.length_append,c.len] at ln
  apply Classical.byContradiction;intro no
  have high (v : V) (mv:v∈X) : U.length≤2*degOn D v U :=by
    have h:=degreeMono sub v U
    have low : ¬2*degOn G v U<U.length :=fun lt=>no ⟨v,((off v).mp mv).1,((off v).mp mv).2,lt⟩
    omega
  have cl (a : V) (ma:a∈X) (b : V) (mb:b∈X) (ne:a≠b) : B a b :=by
    have u:=(off a).mp ma;have v:=(off b).mp mb
    refine ⟨u.1,v.1,Classical.byContradiction (fun h=>?_)⟩
    have s:=sat a b u.1 v.1 ne h
    have h1:=high a ma;have h2:=high b mb;omega
  have long : MaxCycleAt B L:=fun n lt=>none n (by omega)
  obtain ⟨x,mx,lt⟩:=outsideCliqueLow (simpleOnSet sd U) d big long nx (by omega) p (fun v mv=>((off v).mp mv).2) cl
  change 2*degOn (OnSet D U) x U<U.length at lt
  rw [degreeInduced ((off x).mp mx).1] at lt;exact (Nat.not_lt_of_ge (high x mx)) lt
#print axioms brandtLowOutside
end A5


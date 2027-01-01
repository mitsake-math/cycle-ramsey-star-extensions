import A5SExactWeight
namespace A5
variable {V:Type} [DecidableEq V]
def SingleRoot {q m:Nat}(R:Graph V)(p:Split V q m):Prop:=∀x y i j,x∈p.x→y∈p.x→i∈p.u→j∈p.u→R x i→R y j→Walk (Induced R p.x) x y→i=j
theorem rootLabels {F R B:Graph V}{q m:Nat}(p:Split V q m)(o:Old F R B)(c:V)(touch:SingleRoot R p):
    ∃ f:V→V,(∀x,x∈p.u→f x=x) ∧ (∀i j,R i j→(i∈p.u ∧ j∈p.u) ∨ f i=f j):=by
  classical
  have sr : Simple (Induced R p.x) := ⟨fun i e => o.1.1 _ e.2.2,
    fun i j e => ⟨e.2.1,e.1,o.1.2 _ _ e.2.2⟩⟩
  let A := fun x i => i ∈ p.u ∧ ∃ y, y ∈ p.x ∧ R y i ∧ Walk (Induced R p.x) x y
  have uniq : ∀ x i j, A x i → A x j → i = j := by
    rintro x i j ⟨mi,y,my,e,h⟩ ⟨mj,z,mz,g,t⟩
    exact touch y z i j my mz mi mj e g ((h.flip sr).concat t)
  let root := fun x => if h : ∃ i, A x i then Classical.choose h else c
  have fixed : ∀ x i, A x i → root x = i := by
    intro x i h
    have a : ∃ j, A x j := ⟨_,h⟩
    simp only [root,dif_pos a]
    exact uniq _ _ _ (Classical.choose_spec a) h
  let f := fun i => if i ∈ p.u then i else root i
  refine ⟨f,fun i hi=>by simp [f,hi],?_⟩
  intro i j r
  by_cases no:i∈p.u ∧ j∈p.u
  · exact .inl no
  right
  by_cases mi : i ∈ p.u
  · have mj : j ∉ p.u := fun t => no ⟨mi,t⟩
    simp [f,mi,mj,fixed j i ⟨mi,j,(p.mem _).mpr mj,o.1.2 _ _ r,.refl⟩]
  by_cases mj : j ∈ p.u
  · simp [f,mi,mj,fixed i j ⟨mj,i,(p.mem _).mpr mi,r,.refl⟩]
  have step : Walk (Induced R p.x) i j :=
    .step .refl ⟨(p.mem _).mpr mi,(p.mem _).mpr mj,r⟩
  have trans : ∀ x y t, Walk (Induced R p.x) x y → A y t → A x t := by
    rintro x y t h ⟨mt,z,mz,g,v⟩
    exact ⟨mt,z,mz,g,h.concat v⟩
  simp only [f,if_neg mi,if_neg mj]
  by_cases use : ∃ t, A i t
  · obtain ⟨t,ht⟩ := use
    rw [fixed _ _ ht,fixed _ _ (trans _ _ _ (step.flip sr) ht)]
  have no' : ¬∃ t, A j t := fun ⟨t,ht⟩ => use ⟨t,trans _ _ _ step ht⟩
  simp [root,use,no']
theorem noRedSingleRoot {F R B:Graph V}{q m n:Nat}(p:Split V q m)(o:Old F R B)(x:V)(touch:SingleRoot R p)(core:q<n)(outside:m+1<n):¬Nonempty (Cycle R n):=by
  rintro ⟨cy⟩;obtain ⟨f,fix,edges⟩:=rootLabels p o x touch
  have r:=redBound cy p.u p.x f fix (fun a=>by by_cases h:a∈p.u;exact .inl h;exact .inr ((p.mem a).mpr h)) edges
  rw [p.lu,p.lx] at r;omega
theorem noBluePair {B:Graph V}{q m d:Nat}(p:Split V q m)(c:Cycle B d)(a b:V)
    (inside:∀x,x∈c.s→x∈p.u→c.next x∈p.u→Pair a b x (c.next x))(limit:2*m+1<d):False:=by
  have bound:=blueBound c p.x a b (fun x hx=>by
    by_cases u:x∈p.u
    · by_cases v:c.next x∈p.u
      · exact .inr (.inr (inside x hx u v))
      · exact .inr (.inl ((p.mem _).mpr v))
    · exact .inl ((p.mem _).mpr u))
  rw [p.lx] at bound;omega
theorem largeSafe {F R B:Graph V}{n k:Nat}(o:Old F R B)(hk:3≤k)(hn:2*k≤n)(l:Large R B n k):Safe F R B n (2*k):=by
  refine ⟨o.1,o.2.1,o.2.2.1,o.2.2.2,?_⟩
  rcases l.kind with first|second
  · obtain ⟨⟨a,b,inside⟩,touch⟩:=first
    refine ⟨noRedSingleRoot l.p o a touch (by omega) (by omega),?_⟩
    rintro ⟨c⟩;exact noBluePair l.p c a b (fun x hx u v=>inside _ _ u v (c.edge _ hx)) (by omega)
  · obtain ⟨z,zu,no,⟨t,near⟩,a,b,away⟩:=second
    have forced(x:V)(hx:x∈l.p.x):R x z:=(o.2.2.1 x z (fun eq=>(l.p.mem x).mp hx (eq ▸ zu))).resolve_right (fun e=>no ⟨x,hx,e⟩)
    have touch:SingleRoot R l.p:=by
      intro x y i j hx hy hi hj ri rj _
      exact (l.one x hx i z hi zu ri (forced _ hx)).trans (l.one y hy j z hj zu rj (forced _ hy)).symm
    refine ⟨noRedSingleRoot l.p o z touch (by omega) (by omega),?_⟩;rintro ⟨c⟩
    have out(y:V)(e:B z y):y=t:=by
      by_cases hu:y∈l.p.u
      · exact near y hu e
      · exact False.elim (no ⟨y,(l.p.mem _).mpr hu,o.2.1.2 _ _ e⟩)
    have off:=leafOff c z t out (fun y e=>out y (o.2.1.2 _ _ e))
    exact noBluePair l.p c a b (fun x hx u v=>away _ _ u v (fun h=>off (h ▸ hx)) (fun h=>off (h ▸ c.inside _ hx)) (c.edge _ hx)) (by omega)
#print axioms largeSafe
end A5

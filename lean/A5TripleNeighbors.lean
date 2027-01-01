import A5MaxIndependent
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V]
def makeShiftTriangle {R B : Graph V} {m : Nat} (h : DFrame R B m) {x a b d : V}
    (mx : x∈h.X) (nd : [a,b,d].Nodup) (mem : [a,b,d]⊆h.c.s) (red : ∀ i,i∈[a,b,d] → R x i) :
    ShiftTriangle h := by
  let L := [a,b,d]
  have known (i j : V) (mi : i∈L) (mj : j∈L) (ne : i≠j) := shiftedPairData h.sr h.cover h.c
    (by have := h.hm; omega) h.no1 h.no2 (h.off x mx) (mem mi) (mem mj) ne (red i mi) (red j mj)
  have inj (i j : V) (mi : i∈L) (mj : j∈L) (eq : h.c.next i=h.c.next j) : i=j :=
    (h.c.inv i (mem mi)).symm.trans ((congrArg h.c.prev eq).trans (h.c.inv j (mem mj)))
  have nn : (L.map h.c.next).Nodup := List.pairwise_map.mpr (nd.imp_of_mem (fun mi mj ne eq => ne (inj _ _ mi mj eq)))
  refine ⟨h.c.next a,h.c.next b,h.c.next d,nn,?_,?_,?_⟩
  · intro i mi; change i∈L.map h.c.next at mi; obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mi; exact h.c.inside u (mem mu)
  · intro i j mi mj ne; change i∈L.map h.c.next at mi; change j∈L.map h.c.next at mj
    obtain ⟨ii,mii,rfl⟩ := List.mem_map.mp mi; obtain ⟨jj,mjj,rfl⟩ := List.mem_map.mp mj
    exact (known ii jj mii mjj (fun eq => ne (congrArg h.c.next eq))).2.2.1
  intro t mt i j mi mj ne; change i∈L.map h.c.next at mi; change j∈L.map h.c.next at mj
  obtain ⟨ii,mii,rfl⟩ := List.mem_map.mp mi; obtain ⟨jj,mjj,rfl⟩ := List.mem_map.mp mj
  have z := known ii jj mii mjj (fun eq => ne (congrArg h.c.next eq))
  by_cases tx : t=x
  · subst t; exact .inl z.2.2.2.1
  exact z.2.2.2.2.2 t (h.off _ mt) tx

def NoNextOutside {R B : Graph V} {m : Nat} (h : DFrame R B m) (x : V) :=
  ∀ y,y∈h.X → ∀ i,i∈h.c.s → R x i → ¬R y (h.c.next i) ∧ ¬R y (h.c.prev i)

/-- When outside neighbourhoods do not touch the anchored one along the
cycle, every union with that anchor is independent. -/
theorem noNextIndependent {R B : Graph V} {m : Nat} (h : DFrame R B m) {x : V} (mx : x∈h.X)
    (no : NoNextOutside h x) {y : V} (my : y∈h.X) {i : V} (mi : i∈h.c.s) (e : R x i ∨ R y i) :
    ¬(R x (h.c.next i) ∨ R y (h.c.next i)) := by
  rcases e with xi|yi
  · exact fun e => e.elim (no x mx i mi xi).1 (no y my i mi xi).1
  rintro (xj|yj)
  · have o := (no y my _ (h.c.inside _ mi) xj).2; rw [h.c.inv i mi] at o; exact o yi
  exact noConsecutiveExternal h.sr h.c (by have := h.hm; omega) h.no1 (h.off y my) mi yi yj

theorem noNextBase {R B : Graph V} {m : Nat} (h : DFrame R B m) {x a b d : V}
    (mx : x∈h.X) (nd : [a,b,d].Nodup) (mem : [a,b,d]⊆h.c.s) (red : ∀ i,i∈[a,b,d] → R x i)
    (no : NoNextOutside h x) :
    ∃ T : List V,T.Nodup ∧ T⊆h.c.s ∧ T.length=m ∧ (∀ i,i∈T → h.c.next i∉T) ∧
      (∀ i j,i∈h.X → j∈h.X → i≠j → ∀ t,t∈T ↔ t∈h.c.s ∧ (R i t ∨ R j t)) := by
  let D := makeShiftTriangle h mx nd mem red
  let O := redUnion R D.pool
  have pf := (poolFacts h.c.s h.c.nd D.nd D.mem).2.2
  have none (y : V) (my : y∈h.X) (t : V) (td : t∈[D.a,D.b,D.d]) : ¬R y t := by
    change t∈[a,b,d].map h.c.next at td
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp td
    exact (no y my u (mem mu) (red u mu)).1
  have ok (i j : V) (mi : i∈h.X) (mj : j∈h.X) (t : V) : t∈O i j ↔ t∈h.c.s ∧ (R i t ∨ R j t) := by
    rw [show O i j=redUnion R D.pool i j from rfl, redUnionMem,show D.pool=trianglePool h.c.s D.a D.b D.d from rfl,pf t]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    rintro ⟨m,r⟩; exact ⟨⟨m,fun z => r.elim (none i mi t z) (none j mj t z)⟩,r⟩
  have sym (i j : V) (mi : i∈h.X) (mj : j∈h.X) (t : V) : t∈O i j ↔ t∈O j i := by rw [ok i j mi mj,ok j i mj mi,or_comm]
  have nod (i j : V) : (O i j).Nodup := (poolFacts h.c.s h.c.nd D.nd D.mem).1.sublist List.filter_sublist
  have bound (y : V) (my : y∈h.X) : (O x y).length≤m ∧ (O y x).length≤m := by
    let p := unionFlag R x y
    have bound := independentBound h.c p (by
      intro i mi pi
      have n := noNextIndependent h mx no my mi ((unionFlagOk ..).mp pi)
      cases hh : p (h.c.next i) <;> first | rfl | exact False.elim (n ((unionFlagOk ..).mp hh)))
    have inside (t : V) (e : t∈h.c.s ∧ (R x t ∨ R y t)) : t∈h.c.s.filter p :=
      List.mem_filter.mpr ⟨e.1,(unionFlagOk ..).mpr e.2⟩
    have s1 := size_le (nod x y) (w:=h.c.s.filter p) (fun t e => inside t ((ok _ _ mx my t).mp e))
    have s2 := size_le (nod y x) (w:=h.c.s.filter p) (fun t e => inside t ((ok _ _ mx my t).mp ((sym _ _ my mx t).mp e)))
    omega
  obtain ⟨y,my,yx'⟩ := fresh (bans:=[x]) h.nx (by have := h.hm; simp [h.lx]; omega)
  have yx : y≠x := by simpa using yx'
  obtain ⟨z,mz,nz⟩ := fresh (bans:=[x,y]) h.nx (by have := h.hm; simp [h.lx]; omega)
  have zx : z≠x ∧ z≠y := by simpa using nz
  let T := O x y
  have triple (t : V) (mt : t∈h.X) (tx : t≠x) (ty : t≠y) := consecutiveHall h D (x:=y) (y:=x) (z:=t)
    (by simp [yx,Ne.symm tx,Ne.symm ty]) (by intro i hi; simp at hi; grind) (bound y my).2 (bound t mt).1
  have zt := triple z mz zx.1 zx.2
  have lenT : T.length=m := by
    have l1 := size_le (nod x y) (w:=O y x) (fun t m => (sym _ _ mx my t).mp m)
    have l2 := size_le (nod y x) (w:=T) (fun t m => (sym _ _ mx my t).mpr m)
    change (O x y).length≤_ at l1
    change (O y x).length≤(O x y).length at l2
    change (O x y).length=m; have r : (O y x).length=m := zt.1; omega
  have anchor (t : V) (mt : t∈h.X) (tx : t≠x) (v : V) : v∈T ↔ v∈O x t := by
    by_cases ty : t=y
    · subst t; exact Iff.rfl
    exact (sym _ _ mx my v).trans ((triple t mt tx ty).2.2 v)
  have allred (t v : V) (mt : t∈h.X) (mv : v∈h.c.s) (r : R t v) : v∈T := by
    by_cases tx : t=x
    · subst t; exact (ok _ _ mx my v).mpr ⟨mv,.inl r⟩
    exact (anchor t mt tx v).mpr ((ok _ _ mx mt v).mpr ⟨mv,.inr r⟩)
  refine ⟨T,nod x y,fun i mi => ((ok _ _ mx my i).mp mi).1,lenT,?_,?_⟩
  · intro i mi nv
    have a := (ok _ _ mx my i).mp mi; have b := (ok _ _ mx my _).mp nv
    exact noNextIndependent h mx no my a.1 a.2 b.2
  intro i j mi mj ne v
  apply Iff.trans _ (ok i j mi mj v)
  by_cases ix : i=x
  · subst i; exact anchor j mj (Ne.symm ne) v
  by_cases jx : j=x
  · subst j; exact (anchor i mi ix v).trans (sym _ _ mx mi v)
  have lo (a b : V) (ma : a∈h.X) (mb : b∈h.X) : (O a b).length≤m := by
    rw [←lenT]; apply size_le (nod a b); intro t mt
    obtain ⟨m,r⟩ := (ok _ _ ma mb t).mp mt
    exact r.elim (allred a t ma m) (allred b t mb m)
  have q := consecutiveHall h D (x:=x) (y:=i) (z:=j) (by simp [Ne.symm ix,Ne.symm jx,ne])
    (by intro t mem; simp at mem; grind) (bound i mi).1 (lo i j mi mj)
  exact (anchor i mi ix v).trans (q.2.2 v)
#print axioms noNextBase
end A5

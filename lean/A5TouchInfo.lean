import A5Touching
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V]
structure AdjInfo {R B : Graph V} {m : Nat} (h : DFrame R B m) (x y a : V) where
  Q : List V
  nq : Q.Nodup
  lq : Q.length=m+1
  old : Q⊆h.c.s
  union : ∀ z,z∈h.X → z≠y → ∀ t,t∈Q ↔ t∈h.c.s ∧ (R y t ∨ R z t)
  majority : ∀ z,z∈h.X → z≠y → R z a ∧ ¬R z (h.c.next a)
  member : a∈Q ∧ h.c.next a∈Q

/-- For an adjacent pair of outside neighbourhoods, their full union
has size m+1 and is identical for pairs (y,z), z distinct from y. -/
theorem adjacentInfo {R B : Graph V} {m : Nat} (h : DFrame R B m) {x y a b d : V}
    (mx : x∈h.X) (my : y∈h.X) (xy : x≠y)
    (nd : [a,b,d].Nodup) (mem : [a,b,d]⊆h.c.s) (red : ∀ i,i∈[a,b,d] → R x i)
    (hit : R y (h.c.next a)) : Nonempty (AdjInfo h x y a) := by
  let v := h.c.next a
  let D := makeShiftTriangle h mx nd mem red
  let U := redUnion R h.c.s
  let O := redUnion R D.pool
  let Q := U x y
  have va : v=D.a := rfl
  have ma := mem (show a∈[a,b,d] by simp)
  have va' : v∈h.c.s := h.c.inside _ ma
  have re := red a (by simp)
  have pf := (poolFacts h.c.s h.c.nd D.nd D.mem).2.2
  have dis : v∉D.pool := by intro t; exact ((pf v).mp t).2 (by simp [va])
  have noFlag (s t : V) : v∉O s t := fun e => dis (redUnionMem.mp e).1
  have nn (s t : V) : (O s t).Nodup := (poolFacts h.c.s h.c.nd D.nd D.mem).1.sublist List.filter_sublist
  have N (s t : V) : (U s t).Nodup := h.c.nd.sublist List.filter_sublist
  have include' (s t : V) (memv : R s v ∨ R t v) : (v::O s t)⊆U s t := by
    intro j mj; rcases List.mem_cons.mp mj with rfl|mj;exact redUnionMem.mpr ⟨va',memv⟩
    have q := redUnionMem.mp mj; exact redUnionMem.mpr ⟨((pf j).mp q.1).1,q.2⟩
  have upper (i j : V) (mi : i∈h.X) (mj : j∈h.X) (ne : i≠j) : (U i j).length≤m+1 := by
    have z := externalUnionBound h.sr h.c (by have := h.hm; omega) h.no1 h.no2 (h.off _ mi) (h.off _ mj) ne
      (unionFlag R i j) (unionFlagOk R i j)
    change (h.c.s.filter (unionFlag R i j)).length≤_; omega
  have qual (i j : V) (mi : i∈h.X) (mj : j∈h.X) (ne : i≠j) (vhit : R i v ∨ R j v) : (O i j).length≤m := by
    have b := upper i j mi mj ne
    have f := size_le (List.nodup_cons.mpr ⟨noFlag i j,nn i j⟩) (include' i j vhit)
    simp only [List.length_cons] at f;omega
  have tight (i j : V) (mi : i∈h.X) (mj : j∈h.X) (ne : i≠j) (vhit : R i v ∨ R j v) (lt : (O i j).length=m) :
      (U i j).length=m+1 ∧ ∀ t,t∈U i j ↔ t=v ∨ t∈O i j := by
    have b := upper i j mi mj ne
    have n := List.nodup_cons.mpr ⟨noFlag i j,nn i j⟩
    have inc := include' i j vhit; have l := size_le n inc; simp only [List.length_cons] at l
    have eq : (v::O i j).length=(U i j).length := by simp only [List.length_cons];omega
    exact ⟨by omega,fun t => ⟨fun h => List.mem_cons.mp (fullBySize n (N i j) inc eq t h),fun h => inc (List.mem_cons.mpr h)⟩⟩
  have pair (z : V) (mz : z∈h.X) (zx : z≠x) (zy : z≠y) :=
    consecutiveHall h D (x:=x) (y:=y) (z:=z) (by simp [xy,Ne.symm zx,Ne.symm zy])
      (by intro t mt; simp at mt; grind) (qual x y mx my xy (.inr hit)) (qual y z my mz (Ne.symm zy) (.inl hit))
  obtain ⟨z,mz,zxy⟩ := fresh (bans:=[x,y]) h.nx (by have := h.hm; simp [h.lx];omega)
  have e : z≠x ∧ z≠y := by simpa using zxy
  have first := tight x y mx my xy (.inr hit) (pair z mz e.1 e.2).1
  have actual (t : V) (mt : t∈h.X) (ty : t≠y) (i : V) : i∈Q ↔ i∈h.c.s ∧ (R y i ∨ R t i) := by
    by_cases tx : t=x
    · subst t; exact redUnionMem.trans (by rw [or_comm])
    have p := pair t mt tx ty
    have second := tight y t my mt (Ne.symm ty) (.inl hit) p.2.1
    exact (first.2 i).trans (((or_congr Iff.rfl (p.2.2 i)).trans (second.2 i).symm).trans redUnionMem)
  have av : a∈Q := redUnionMem.mpr ⟨ma,.inl re⟩
  have vv : v∈Q := redUnionMem.mpr ⟨va',.inr hit⟩
  have ny : ¬R y a := fun r => noConsecutiveExternal h.sr h.c (by have := h.hm;omega) h.no1 (h.off _ my) ma r hit
  refine ⟨⟨Q,N x y,first.1,fun t mt => (redUnionMem.mp mt).1,actual,?_,av,vv⟩⟩
  intro t mt ty
  have p := ((actual t mt ty a).mp av).2.resolve_left ny
  exact ⟨p,noConsecutiveExternal h.sr h.c (by have := h.hm;omega) h.no1 (h.off _ mt) ma p⟩
#print axioms adjacentInfo
end A5

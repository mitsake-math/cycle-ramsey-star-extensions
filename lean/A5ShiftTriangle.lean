import A5ShortCycle
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1400000
variable {V : Type} [DecidableEq V]

/-- Inserting a three-vertex path bridging distinct outside vertices
gives exactly two vertices more than the alternating cycle on X. -/
theorem bridgeThree {G : Graph V} (sg : Simple G) {u X : List V} {D : Nat}
    (gap : Gaps G u X D) (nu : u.Nodup) (nx : X.Nodup) (dis : ∀ a, a∈X → a∉u)
    (room : X.length+2+D≤u.length) {x y a b c : V} (mx : x∈X) (my : y∈X) (xy : x≠y)
    (ma : a∈u) (mb : b∈u) (mc : c∈u) (ac : a≠c)
    (xa : G x a) (ab : G a b) (bc : G b c) (yc : G y c) :
    Nonempty (Cycle G (2*X.length+2)) := by
  obtain ⟨xs,ns,lx,sub⟩ := interiors nx my mx (Ne.symm xy)
  obtain ⟨w,hw,nw,lw,mem⟩ := weave gap nu dis ns sub [a,b,c] (by simp; omega)
  have xu := dis x mx; have yu := dis y my
  have xy' : x∉xs ∧ y∉xs := by simp [List.nodup_cons] at ns; grind
  have avoid : ∀ i, i∈w → i≠x ∧ i≠y ∧ i≠a ∧ i≠b ∧ i≠c := by
    intro i hi; rcases mem i hi with h|⟨h,t⟩
    · have sx : i∈X := sub (by simp [h]); have := dis i sx; grind
    · simp at t; grind
  have nab : a≠b := by rintro rfl; exact sg.1 _ ab
  have nbc : b≠c := by rintro rfl; exact sg.1 _ bc
  have nn : (x::a::b::c::y::w).Nodup := by simp only [List.nodup_cons,List.mem_cons]; grind
  exact closeChain nn (by simp; omega) (by omega) ⟨xa,ab,bc,sg.2 _ _ yc,hw⟩

theorem switchGaps {R B : Graph V} (sr : Simple R) (sb : Simple B)
    (cover : ∀ a b, a≠b → R a b ∨ B a b) {n : Nat} (c : Cycle R n) (len : 3≤n)
    (no1 : ¬Nonempty (Cycle R (n+1))) (no2 : ¬Nonempty (Cycle R (n+2)))
    {X : List V} (off : ∀ a, a∈X → a∉c.s) : Gaps B c.s X (n/2+1) := by
  classical
  intro x y mx my xy
  let p (t : V) := decide (R x t ∨ R y t)
  refine ⟨c.s.filter p,externalUnionBound sr c len no1 no2 (off x mx) (off y my) xy p (by simp [p]),?_⟩
  intro i mi no
  have na : ¬(R x i ∨ R y i) := fun h => no (List.mem_filter.mpr ⟨mi,by simpa [p] using h⟩)
  exact ⟨(cover x i (by rintro rfl; exact off x mx mi)).resolve_left (fun e => na (.inl e)),
    sb.2 _ _ ((cover y i (by rintro rfl; exact off y my mi)).resolve_left (fun e => na (.inr e)))⟩

/-- When L≥2|X|+6, three red neighbours of a single outside point are
already impossible in a safe colouring. This uses an arbitrary X of
at least two outside vertices, not a computational cutoff. -/
theorem noThreeForLongCycle {R B : Graph V} (sr : Simple R) (sb : Simple B)
    (cover : ∀ a b, a≠b → R a b ∨ B a b) {n : Nat} (c : Cycle R n)
    (no1 : ¬Nonempty (Cycle R (n+1))) (no2 : ¬Nonempty (Cycle R (n+2)))
    {X : List V} (nx : X.Nodup) (off : ∀ a, a∈X → a∉c.s) (enough : 2≤X.length)
    (room : 2*X.length+6≤n) (noblue : ¬Nonempty (Cycle B (2*X.length+2)))
    {x a b d : V} (mx : x∈X) (ma : a∈c.s) (mb : b∈c.s) (md : d∈c.s)
    (ab : a≠b) (ad : a≠d) (bd : b≠d) (xa : R x a) (xb : R x b) (xd : R x d) : False := by
  have gap := switchGaps sr sb cover c (by omega) no1 no2 off
  obtain ⟨y,my,ne⟩ := fresh (bans := [x]) nx (by simp; omega)
  have xy : x≠y := by simpa [ne_comm] using ne
  have self (i : V) (mi : i∈c.s) (hi : R x i) : B x (c.next i) :=
    (cover _ _ (by rintro e; exact off x mx (e ▸ c.inside i mi))).resolve_left
      (noConsecutiveExternal sr c (by omega) no1 (off _ mx) mi hi)
  have q (i j : V) (mi : i∈c.s) (mj : j∈c.s) (ij : i≠j) (xi : R x i) (xj : R x j) :=
    (shiftsPure sr cover c (by omega) no1 no2 (off x mx) mi mj ij xi xj).1.1
  have cs (a : V) (ma : a∈c.s) : y ≠ c.next a := fun eq => off y my (eq ▸ c.inside a ma)
  have axb := q a b ma mb ab xa xb; have bxd := q b d mb md bd xb xd; have axd := q a d ma md ad xa xd
  have mk (i j k : V) (mi : i∈c.s) (mj : j∈c.s) (mk : k∈c.s) (ik : i≠k) (xi : R x i)
      (ij : B (c.next i) (c.next j)) (jk : B (c.next j) (c.next k)) (yk : B y (c.next k)) : False := by
    apply noblue (bridgeThree sb gap c.nd nx off (by rw [c.len]; omega) mx my xy
      (c.inside _ mi) (c.inside _ mj) (c.inside _ mk) _ (self i mi xi) ij jk yk)
    exact fun eq => ik ((c.inv i mi).symm.trans ((congrArg c.prev eq).trans (c.inv k mk)))
  by_cases e : B y (c.next d)
  · exact mk a b d ma mb md ad xa axb bxd e
  have rd := (cover y (c.next d) (cs d md)).resolve_right e
  have nr := (noShiftJoin sr c (by omega) no1 no2 (off x mx) md mb (Ne.symm bd) xd xb).2
    y (off y my) xy rd
  exact mk a d b ma md mb ab xa axd (sb.2 _ _ bxd) ((cover y (c.next b) (cs b mb)).resolve_left nr)
#print axioms noThreeForLongCycle
end A5

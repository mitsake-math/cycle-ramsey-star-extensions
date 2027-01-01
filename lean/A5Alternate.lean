import A5Gap
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V]

private theorem manyBits {A B C : Prop} (ab : (¬A ∧ ¬B) → (¬B ∧ ¬C))
    (bc : (¬B ∧ ¬C) → (¬C ∧ ¬A)) (ca : (¬C ∧ ¬A) → (¬A ∧ ¬B))
    (bad : ¬(¬A ∧ ¬B)) : (A ∧ B) ∨ (B ∧ C) ∨ (C ∧ A) := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp_all
private theorem meetBits {A B C A' B' C' : Prop}
    (p : (A ∧ B) ∨ (B ∧ C) ∨ (C ∧ A)) (q : (A' ∧ B') ∨ (B' ∧ C') ∨ (C' ∧ A'))
    (x : A → ¬A') (y : B → ¬B') (z : C → ¬C') : False := by
  rcases p with h|h|h <;> rcases q with j|j|j <;> first
    | exact x h.1 j.1 | exact x h.1 j.2 | exact x h.2 j.1 | exact x h.2 j.2
    | exact y h.1 j.1 | exact y h.1 j.2 | exact y h.2 j.1 | exact y h.2 j.2
    | exact z h.1 j.1 | exact z h.1 j.2 | exact z h.2 j.1 | exact z h.2 j.2
/-- Three gap lists in a cyclic arrangement. If a 2k-cycle is absent,
the first gap list is contained in the second, whose size is minimal. -/
theorem alternateList {R B : Graph V} (sr : Simple R) (sb : Simple B)
    (cover : ∀ a b, a≠b → R a b ∨ B a b) {n : Nat} (c : Cycle R n)
    (no1 : ¬Nonempty (Cycle R (n+1))) (no2 : ¬Nonempty (Cycle R (n+2)))
    {X xs : List V} {x y z : V} (nd : (x::y::z::xs).Nodup)
    (sub : (x::y::z::xs)⊆X) (off : ∀ a, a∈X → a∉c.s)
    (len : 2*(xs.length+3)≤n) : Nonempty (Cycle B (2*(xs.length+3))) := by
  classical
  let p (a b t : V) : Bool := decide (¬R a t ∧ ¬R b t)
  have bound (a b : V) (ma : a∈X) (mb : b∈X) (ab : a≠b) :
      (c.s.filter (fun i => !(p a b i))).length ≤ n/2+1 := by
    apply externalUnionBound sr c (by omega) no1 no2 (off a ma) (off b mb) ab
    intro t; simp [p]
  have good (a b i : V) (ma : a∈X) (mb : b∈X) (mi : i∈c.s) (pi : p a b i=true) :
      B a i ∧ B i b := by
    obtain ⟨na,nb⟩ := (of_decide_eq_true pi : ¬R a i ∧ ¬R b i)
    exact ⟨(cover a i (by rintro rfl; exact off a ma mi)).resolve_left na,
      sb.2 _ _ ((cover b i (by rintro rfl; exact off b mb mi)).resolve_left nb)⟩
  have gaps : Gaps B c.s X (n/2+1) := by
    intro a b ma mb ab
    refine ⟨c.s.filter (fun i => !(p a b i)),bound a b ma mb ab,?_⟩
    intro i mi ni
    apply good a b i ma mb mi
    cases h : p a b i with
    | false => exact False.elim (ni (List.mem_filter.mpr ⟨mi,by simp [h]⟩))
    | true => rfl
  have plenty (a b : V) (ma : a∈X) (mb : b∈X) (ab : a≠b) :
      xs.length+2≤(c.s.filter (p a b)).length := by
    have h1 := (cutLength c.s (p a b)).trans c.len; have h2 := bound a b ma mb ab
    omega
  apply Classical.byContradiction; intro no
  have obstacle (a b d : V) (nn : (a::b::d::xs).Nodup) (sm : (a::b::d::xs)⊆X) :
      (∀ i, i∈c.s → p a b i=true → p b d i=true) ∧ (c.s.filter (p b d)).length≤xs.length+2 := by
    have ma := sm (show a∈a::b::d::xs by simp)
    have mb := sm (show b∈a::b::d::xs by simp)
    have md := sm (show d∈a::b::d::xs by simp)
    have ab : a≠b := by simp only [List.nodup_cons,List.mem_cons,not_or] at nn; exact nn.1.1
    have bd : b≠d := by simp only [List.nodup_cons,List.mem_cons,not_or] at nn; exact nn.2.1.1
    have forbid (r : V) (mr : r∈c.s) (gr : p a b r=true) :
        ¬xs.length+2+(if p b d r then 1 else 0)≤(c.s.filter (p b d)).length := by
      intro last
      obtain ⟨ar,rb⟩ := good a b r ma mb mr gr
      exact no (closeThreeGaps gaps c.nd off nn sm (by rw [c.len]; omega) mr ar rb
        (p b d) (fun i mi hi => good b d i mb md mi hi) last)
    constructor
    · intro i mi hi
      cases h : p b d i with
      | true => rfl
      | false =>
        have f := forbid i mi hi; simp [h] at f
        have := plenty b d mb md bd; omega
    have non := plenty a b ma mb ab
    obtain ⟨r,mr⟩ := List.exists_mem_of_length_pos (l := c.s.filter (p a b)) (by omega)
    obtain ⟨old,gr⟩ := List.mem_filter.mp mr
    have f := forbid r old gr
    cases h : p b d r <;> simp [h] at f <;> omega
  have nz : (y::z::x::xs).Nodup := by simp only [List.nodup_cons,List.mem_cons,not_or] at nd ⊢; grind
  have nu : (z::x::y::xs).Nodup := by simp only [List.nodup_cons,List.mem_cons,not_or] at nd ⊢; grind
  have sz : (y::z::x::xs)⊆X := by intro i mi; apply sub; simp only [List.mem_cons] at mi ⊢; grind
  have su : (z::x::y::xs)⊆X := by intro i mi; apply sub; simp only [List.mem_cons] at mi ⊢; grind
  obtain ⟨hxy,_⟩ := obstacle x y z nd sub
  obtain ⟨hyz,_⟩ := obstacle y z x nz sz
  obtain ⟨hzx,small⟩ := obstacle z x y nu su
  have mx := sub (show x∈x::y::z::xs by simp)
  have my := sub (show y∈x::y::z::xs by simp)
  have mz := sub (show z∈x::y::z::xs by simp)
  have many (i : V) (mi : i∈c.s) (bad : p x y i=false) :
      (R x i ∧ R y i) ∨ (R y i ∧ R z i) ∨ (R z i ∧ R x i) := by
    have e := hxy i mi; have f := hyz i mi; have g := hzx i mi
    simp only [p,decide_eq_true_eq,decide_eq_false_iff_not] at e f g bad
    exact manyBits e f g bad
  have ig (i : V) (mi : i∈c.s) (bad : p x y i=false) : p x y (c.next i)=true := by
    cases h : p x y (c.next i) with
    | true => rfl
    | false =>
      have m := many i mi bad; have m' := many _ (c.inside i mi) h
      have indep (u : V) (mu : u∈X) := noConsecutiveExternal sr c (by omega) no1 (off u mu) mi
      have rx := indep x mx; have ry := indep y my; have rz := indep z mz
      exact False.elim (meetBits m m' rx ry rz)
  have le := injection (c.nd.sublist (List.filter_sublist (p := fun i => !(p x y i)))) c.next
    (w := c.s.filter (p x y)) (by
      intro a ma b mb eq
      exact (c.inv _ (List.mem_filter.mp ma).1).symm.trans
        ((congrArg c.prev eq).trans (c.inv _ (List.mem_filter.mp mb).1))) (by
      intro i mi
      obtain ⟨m,pm⟩ := List.mem_filter.mp mi
      exact List.mem_filter.mpr ⟨c.inside i m, ig i m (by simpa using pm)⟩)
  have total := (cutLength c.s (p x y)).trans c.len; omega

theorem alternatingBlueCycle {R B : Graph V} (sr : Simple R) (sb : Simple B)
    (cover : ∀ a b, a≠b → R a b ∨ B a b) {n k : Nat} (hk : 3≤k) (len : 2*k≤n)
    (c : Cycle R n) (no1 : ¬Nonempty (Cycle R (n+1))) (no2 : ¬Nonempty (Cycle R (n+2)))
    {X : List V} (nd : X.Nodup) (out : ∀ a, a∈X → a∉c.s) (size : k≤X.length) :
    Nonempty (Cycle B (2*k)) := by
  let W := X.take k
  have nw : W.Nodup := nd.sublist (List.take_sublist ..)
  have sub : W ⊆ X := (List.take_sublist ..).subset
  have lw : W.length=k := by simp [W,Nat.min_eq_left size]
  match W, nw, sub, lw with
  | x::y::z::xs, nd', sub', e =>
    simp only [List.length_cons] at e
    have done' := alternateList sr sb cover c no1 no2 nd' sub' out (by omega)
    rwa [show xs.length+3=k by omega] at done'
  | [],_,_,e => simp at e; omega
  | [_],_,_,e => simp at e; omega
  | [_,_],_,_,e => simp at e; omega

#print axioms alternatingBlueCycle
end A5



import A5ThinGap
namespace A5
set_option grind.warning false
variable {V : Type} [DecidableEq V]
/-- If the cycle is at least 2m+3 (all unequal target lengths), no
outside vertex has three red neighbours, including all borderline sizes. -/
theorem noThreeUnequal {R B : Graph V} (sr : Simple R) (sb : Simple B) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L : Nat} (c : Cycle R L) (no1 : ¬Nonempty (Cycle R (L+1))) (no2 : ¬Nonempty (Cycle R (L+2)))
    {X : List V} (nx : X.Nodup) (off : ∀ i, i∈X → i∉c.s)
    (hm : 2≤X.length) (room : 2*X.length+3≤L) (safe : ¬Nonempty (Cycle B (2*X.length+2)))
    {x a b d : V} (mx : x∈X) (ma : a∈c.s) (mb : b∈c.s) (md : d∈c.s)
    (ab : a≠b) (ad : a≠d) (bd : b≠d) (xa : R x a) (xb : R x b) (xd : R x d) : False := by
  classical
  obtain ⟨y,my,yn⟩ := fresh (bans := [x]) nx (by simp; omega)
  have xy : x≠y := by simpa [ne_comm] using yn
  let p (i : V) := decide (R x i ∨ R y i)
  have pf (i : V) : p i=true ↔ R x i ∨ R y i := by simp [p]
  rcases thinOrShift sr c (by omega) no1 (off x mx) (off y my) p pf with thin|⟨h,mh,xh,yh⟩
  · exact twoFromTriangle sr sb cover c no1 no2 nx off hm room safe mx my xy ma mb md ab ad bd xa xb xd p pf (.inl thin)
  obtain ⟨i,j,mi,mj,hi,hj,ij,xi,xj⟩ :
      ∃ i j, i∈c.s ∧ j∈c.s ∧ h≠i ∧ h≠j ∧ i≠j ∧ R x i ∧ R x j := by
    by_cases ha : h=a
    · subst h; exact ⟨b,d,mb,md,ab,ad,bd,xb,xd⟩
    by_cases hb : h=b
    · subst h; exact ⟨a,d,ma,md,ha,bd,ad,xa,xd⟩
    exact ⟨a,b,ma,mb,ha,hb,ab,xa,xb⟩
  rcases yh with before|after
  · exact twoFromTriangle sr sb cover c no1 no2 nx off hm room safe mx my xy mh mi mj hi hj ij xh xi xj p pf (.inr before)
  exact twoFromTriangle sr sb cover (reverseCycle sr c) no1 no2 nx off hm room safe mx my xy mh mi mj hi hj ij xh xi xj p pf (.inr after)

#print axioms noThreeUnequal
end A5

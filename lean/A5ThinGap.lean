import A5Reserve
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1300000
variable {V : Type} [DecidableEq V]

theorem independentBound {G : Graph V} {L : Nat} (c : Cycle G L) (p : V→Bool)
    (ind : ∀ i, i∈c.s → p i=true → p (c.next i)=false) : (c.s.filter p).length ≤ L/2 := by
  have h := injection (c.nd.sublist (List.filter_sublist (p := p))) c.next
    (w := c.s.filter (fun i => !(p i))) (by
      intro i mi j mj eq
      exact (c.inv _ (List.mem_filter.mp mi).1).symm.trans
        ((congrArg c.prev eq).trans (c.inv _ (List.mem_filter.mp mj).1))) (by
      intro i m
      obtain ⟨mi,yes⟩ := List.mem_filter.mp m
      exact List.mem_filter.mpr ⟨c.inside i mi,by simp [ind i mi yes]⟩)
  have h' := (cutLength c.s p).trans c.len; omega

theorem thinOrShift {R : Graph V} (sr : Simple R) {L : Nat} (c : Cycle R L)
    (len : 3≤L) (no1 : ¬Nonempty (Cycle R (L+1))) {x y : V} (ox : x∉c.s) (oy : y∉c.s)
    (p : V→Bool) (pf : ∀ i, p i=true ↔ R x i ∨ R y i) :
    (c.s.filter p).length≤L/2 ∨
      ∃ a, a∈c.s ∧ R x a ∧ (R y (c.next a) ∨ R y (c.prev a)) := by
  by_cases ex : ∃ i, i∈c.s ∧ p i=true ∧ p (c.next i)=true
  · right
    obtain ⟨i,mi,hi,hj⟩ := ex
    rcases (pf i).mp hi with xi|yi <;> rcases (pf (c.next i)).mp hj with xj|yj
    · exact False.elim (noConsecutiveExternal sr c len no1 ox mi xi xj)
    · exact ⟨i,mi,xi,.inl yj⟩
    · exact ⟨c.next i,c.inside i mi,xj,.inr (by rw [c.inv i mi]; exact yi)⟩
    exact False.elim (noConsecutiveExternal sr c len no1 oy mi yi yj)
  left; apply independentBound c p
  intro i mi hi; cases h : p (c.next i) with
  | false => rfl
  | true => exact False.elim (ex ⟨i,mi,hi,h⟩)

theorem eraseCost (l : List V) (v : V) : l.length≤(l.erase v).length+1 := by
  by_cases m : v∈l
  · rw [List.length_erase_of_mem m]; omega
  rw [List.erase_of_not_mem m]; omega

/-- Exploits either a thin exceptional union, or a prescribed member of
that union included in the chosen shifted triangle. -/
theorem twoFromTriangle {R B : Graph V} (sr : Simple R) (sb : Simple B) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L : Nat} (c : Cycle R L) (no1 : ¬Nonempty (Cycle R (L+1))) (no2 : ¬Nonempty (Cycle R (L+2)))
    {X : List V} (nx : X.Nodup) (off : ∀ i, i∈X → i∉c.s)
    (hm : 2≤X.length) (room : 2*X.length+3≤L) (safe : ¬Nonempty (Cycle B (2*X.length+2)))
    {x y a b d : V} (mx : x∈X) (my : y∈X) (xy : x≠y) (ma : a∈c.s) (mb : b∈c.s) (md : d∈c.s)
    (ab : a≠b) (ad : a≠d) (bd : b≠d) (xa : R x a) (xb : R x b) (xd : R x d)
    (p : V→Bool) (pf : ∀ i, p i=true ↔ R x i ∨ R y i) (better : (c.s.filter p).length≤L/2 ∨ R y (c.next a)) : False := by
  let A := c.next a; let B' := c.next b; let D := c.next d
  let pool := c.s.filter (fun i => !(p i))
  let good := ((pool.erase A).erase B').erase D
  have lp := (cutLength c.s p).trans c.len
  change (c.s.filter p).length+pool.length=L at lp
  have total := externalUnionBound sr c (by omega) no1 no2 (off x mx) (off y my) xy p pf
  have l0 := eraseCost pool A; have l1 := eraseCost (pool.erase A) B'; have l2 := eraseCost ((pool.erase A).erase B') D
  have gs : X.length-1≤good.length := by
    change X.length-1 ≤ (((pool.erase A).erase B').erase D).length
    rcases better with thin|ya; omega
    have absent : A∉pool := by
      intro z; have h := (List.mem_filter.mp z).2
      have yes : p A=true := (pf A).mpr (.inr ya); simp [yes] at h
    have eq := List.erase_of_not_mem absent
    rw [eq]
    have l3 := eraseCost pool B'; have l4 := eraseCost (pool.erase B') D; omega
  have pp : pool.Nodup := c.nd.sublist List.filter_sublist
  have ng : good.Nodup := ((pp.erase A).erase B').erase D
  have useful (i : V) (mi : i∈good) : i∈c.s ∧ i≠A ∧ i≠B' ∧ i≠D ∧ B y i ∧ B i x := by
    obtain ⟨id,mi⟩ := ((pp.erase A).erase B').mem_erase_iff.mp mi
    obtain ⟨ib,mi⟩ := (pp.erase A).mem_erase_iff.mp mi
    obtain ⟨ia,mi⟩ := pp.mem_erase_iff.mp mi
    obtain ⟨old,ok⟩ := List.mem_filter.mp mi
    have neg : ¬(R x i ∨ R y i) := fun z => by have := (pf i).mpr z; simp [this] at ok
    exact ⟨old,ia,ib,id,(cover y i (fun e => off y my (e ▸ old))).resolve_left (fun e => neg (.inr e)),
      sb.2 _ _ ((cover x i (fun e => off x mx (e ▸ old))).resolve_left (fun e => neg (.inl e)))⟩
  have gap := switchGaps sr sb cover c (by omega) no1 no2 off
  obtain ⟨z,mz,zx,cs⟩ : ∃ z, z∈X ∧ x≠z ∧ ((z=y ∧ X.length=2) ∨ z≠y) := by
    by_cases is2 : X.length=2
    · exact ⟨y,my,xy,.inl ⟨rfl,is2⟩⟩
    obtain ⟨z,mz,ns⟩ := fresh (bans := [x,y]) nx (by simp; omega)
    simp at ns; exact ⟨z,mz,Ne.symm ns.1,.inr ns.2⟩
  have dab := shiftedPairData sr cover c (by omega) no1 no2 (off x mx) ma mb ab xa xb
  have dad := shiftedPairData sr cover c (by omega) no1 no2 (off x mx) ma md ad xa xd
  have dbd := shiftedPairData sr cover c (by omega) no1 no2 (off x mx) mb md bd xb xd
  have ma' : A∈c.s := dab.1; have mb' : B'∈c.s := dab.2.1; have md' : D∈c.s := dad.2.1
  have ed1 : B A B' := dab.2.2.1; have ed2 : B A D := dad.2.2.1; have ed3 : B B' D := dbd.2.2.1
  have d1 : A≠B' := fun e => sb.1 _ (e ▸ ed1); have d2 : A≠D := fun e => sb.1 _ (e ▸ ed2)
  have d3 : B'≠D := fun e => sb.1 _ (e ▸ ed3)
  rcases dbd.2.2.2.2.2 z (off z mz) (Ne.symm zx) with has|has
  · apply safe (reserveTriangle sb c.nd nx off gap mx my mz xy zx cs (a:=A) (b:=D) (c:=B') (by simp [d2,d1,Ne.symm d3]) _
      dab.2.2.2.1 ed2 (sb.2 _ _ ed3) has (by rw [c.len]; omega) good ng gs _)
    · intro i mi; simp at mi; grind
    intro i mi; obtain ⟨o,ia,ib,id,f,g⟩ := useful i mi; exact ⟨o,by simp [ia,ib,id],f,g⟩
  apply safe (reserveTriangle sb c.nd nx off gap mx my mz xy zx cs (a:=A) (b:=B') (c:=D) (by simp [d1,d2,d3]) _
    dab.2.2.2.1 ed1 ed3 has (by rw [c.len]; omega) good ng gs _)
  · intro i mi; simp at mi; grind
  intro i mi; obtain ⟨o,ia,ib,id,f,g⟩ := useful i mi; exact ⟨o,by simp [ia,ib,id],f,g⟩
#print axioms twoFromTriangle
end A5


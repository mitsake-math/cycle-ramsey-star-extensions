import A5FourEdges
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V]
theorem separatedFour {R B : Graph V} (sr : Simple R) (sb : Simple B) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L m : Nat} (p : Split V L m) (c : Cycle R L) (pc : p.u=c.s)
    (no1 : ¬Nonempty (Cycle R (L+1))) (no2 : ¬Nonempty (Cycle R (L+2)))
    (hm : 4≤m) (len : 9≤L) (two : AtMostTwoOn R p.x p.u) (safe : ¬Nonempty (Cycle B 10))
    {x a b : V} (mx : x∈p.x) (ma : a∈c.s) (mb : b∈c.s) (ab : a≠b) (xa : R x a) (xb : R x b)
    (apart : [c.next a,c.next b,c.prev a,c.prev b].Nodup) : False := by
  have off (t : V) (mt : t∈p.x) : t∉c.s := pc ▸ (p.mem t).mp mt
  have data := shiftedPairData sr cover c (by omega) no1 no2 (off x mx) ma mb ab xa xb
  have rev := shiftedPairData sr cover (reverseCycle sr c) (by omega) no1 no2 (x:=x) (a:=a) (b:=b)
    (off x mx) ma mb ab xa xb
  change c.prev a∈c.s ∧ c.prev b∈c.s ∧ B (c.prev a) (c.prev b) ∧ B x (c.prev a) ∧ B x (c.prev b) ∧
    ∀ y, y∉c.s → y≠x → B y (c.prev a) ∨ B y (c.prev b) at rev
  apply safe (fourEdges sb cover p.nu p.nx (by rwa [p.lu]) (by rwa [p.lx]) (fun v => (p.mem v).mp) two mx apart _
    data.2.2.1 rev.2.2.1 _ _)
  · intro i mi; rw [pc]; simp only [List.mem_cons,List.mem_nil_iff,or_false] at mi
    rcases mi with h|h|h|h <;> subst i <;> first | exact data.1 | exact data.2.1 | exact rev.1 | exact rev.2.1
  · intro i mi; simp only [List.mem_cons,List.mem_nil_iff,or_false] at mi
    rcases mi with h|h|h|h <;> subst i <;> first | exact data.2.2.2.1 | exact data.2.2.2.2.1 | exact rev.2.2.2.1 | exact rev.2.2.2.2.1
  intro y my yx
  exact ⟨data.2.2.2.2.2 y (off y my) yx,rev.2.2.2.2.2 y (off y my) yx⟩

theorem noTwoK5 {R B : Graph V} (sr : Simple R) (sb : Simple B) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L m : Nat} (p : Split V L m) (c : Cycle R L) (pc : p.u=c.s)
    (no1 : ¬Nonempty (Cycle R (L+1))) (no2 : ¬Nonempty (Cycle R (L+2)))
    (hm : 4≤m) (room : 9≤L) (two : AtMostTwoOn R p.x p.u) (safe : ¬Nonempty (Cycle B 10))
    {x a b : V} (mx : x∈p.x) (ma : a∈c.s) (mb : b∈c.s) (xa : R x a) (xb : R x b) : a=b := by
  apply Classical.byContradiction; intro ab
  have off (t : V) (mt : t∈p.x) : t∉c.s := pc ▸ (p.mem t).mp mt
  have skip (a b : V) (ma : a∈c.s) (mb : b∈c.s) (ab : a≠b) (xa : R x a) (xb : R x b)
      (eq : c.next a=c.prev b) : False := by
    let l := c.prev a; let mid := c.next a; let r := c.next b
    have ml : l∈c.s := (cyclePrev c a ma).1; have mm : mid∈c.s := c.inside a ma; have mr : r∈c.s := c.inside b mb
    obtain ⟨lr,far⟩ := endpointsTwoStep c (by omega) ma mb eq
    have plus := shiftedPairData sr cover c (by omega) no1 no2 (off x mx) ma mb ab xa xb
    have minus := shiftedPairData sr cover (reverseCycle sr c) (by omega) no1 no2 (x:=x) (a:=a) (b:=b)
      (off x mx) ma mb ab xa xb
    have lm : B l mid := by change B (c.prev a) (c.next a); rw [eq]; exact minus.2.2.1
    have rr : B mid r := plus.2.2.1
    have xl : B x l := minus.2.2.2.1; have xr : B x r := plus.2.2.2.2.1
    obtain ⟨y,my,yn⟩ := fresh (bans := [x]) p.nx (by simp [p.lx]; omega)
    have xy : x≠y := by simpa [ne_comm] using yn
    have close (i f j : V) (mi : i∈c.s) (mf : f∈c.s) (mj : j∈c.s) (ij : i≠j)
        (xi : B x i) (ie : B i f) (fj : B f j) (yj : B y j) : False := by
      have nd3 : [i,f,j].Nodup := by
        have a : i≠f := by rintro rfl; exact sb.1 _ ie
        have b : f≠j := by rintro rfl; exact sb.1 _ fj
        simp [a,b,ij]
      have sub3 : [i,f,j]⊆p.u := by intro v mv; rw [pc]; simp at mv; rcases mv with rfl|rfl|rfl <;> assumption
      exact safe (fourTriangle sb cover p.nu p.nx (by rwa [p.lu]) (by rwa [p.lx]) (fun v => (p.mem v).mp) two mx my xy nd3 sub3 xi ie fj yj)
    by_cases yl : B y l
    · exact close r mid l mr mm ml (Ne.symm lr) xr (sb.2 _ _ rr) (sb.2 _ _ lm) yl
    by_cases yr : B y r
    · exact close l mid r ml mm mr lr xl lm rr yr
    have yr' := (cover y r (fun e => off y my (e ▸ mr))).resolve_right yr
    have yl' := (cover y l (fun e => off y my (e ▸ ml))).resolve_right yl
    exact separatedFour sr sb cover p c pc no1 no2 hm room two safe my ml mr lr yl' yr' far
  by_cases f : c.next a=c.prev b
  · exact skip a b ma mb ab xa xb f
  by_cases g : c.next b=c.prev a
  · exact skip b a mb ma (Ne.symm ab) xb xa g
  have na : c.next a≠c.next b := fun e => ab ((c.inv a ma).symm.trans ((congrArg c.prev e).trans (c.inv b mb)))
  have pa : c.prev a≠c.prev b := fun e => ab ((cyclePrev c a ma).2.symm.trans ((congrArg c.next e).trans (cyclePrev c b mb).2))
  have all : [c.next a,c.next b,c.prev a,c.prev b].Nodup := by simp [na,pa,f,g,c.diff a ma,c.diff b mb]
  exact separatedFour sr sb cover p c pc no1 no2 hm room two safe mx ma mb ab xa xb all




/-- k=5 diagonal small-neighbourhood branch, including both the
distance-two exception and the separated pair exception. -/
theorem k5SmallRaw (H : Host V) {F R B : Graph V} (order : H.all.length=CriticalSize 10 5)
    (s : Safe F R B 10 10) (c : Cycle R 9) (noNext : ¬Nonempty (Cycle R 11))
    (two : ∀ x, x∉c.s → ∀ a b d, a∈c.s → b∈c.s → d∈c.s → a≠b → a≠d → b≠d → R x a → R x b → ¬R x d) :
    Nonempty (RawLarge R 10 5) := by
  obtain ⟨w,nw,lw,mw⟩ := outside H c.nd
  have ord : H.all.length=13 := order
  have lc := c.len
  let p : Split V 9 4 := ⟨c.s,w,lc,by omega,c.nd,nw,mw⟩
  refine ⟨⟨p,?_⟩⟩
  intro x mx a b ma mb xa xb
  exact noTwoK5 s.1 s.2.1 s.2.2.1 p c rfl s.2.2.2.2.1 noNext (by decide) (by decide)
    (fun x mx => two x ((mw x).mp mx)) s.2.2.2.2.2 mx ma mb xa xb
#print axioms k5SmallRaw
end A5


import A5TwoStep
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V]

theorem noTwoForLongCycle {R B : Graph V} (sr : Simple R) (sb : Simple B) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L m : Nat} (p : Split V L m) (c : Cycle R L) (pc : p.u=c.s)
    (no1 : ¬Nonempty (Cycle R (L+1))) (no2 : ¬Nonempty (Cycle R (L+2)))
    (hm : 2≤m) (room : 2*m+6≤L) (safe : ¬Nonempty (Cycle B (2*m+2)))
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
    have g := switchGaps sr sb cover c (by omega) no1 no2 off
    have close (i f j : V) (mi : i∈c.s) (mf : f∈c.s) (mj : j∈c.s) (ij : i≠j)
        (xi : B x i) (ie : B i f) (fj : B f j) (yj : B y j) : False := by
      apply safe
      rw [←p.lx]
      exact bridgeThree sb g c.nd p.nx off (by rw [p.lx,c.len]; omega) mx my xy mi mf mj ij xi ie fj yj
    by_cases yl : B y l
    · exact close r mid l mr mm ml (Ne.symm lr) xr (sb.2 _ _ rr) (sb.2 _ _ lm) yl
    by_cases yr : B y r
    · exact close l mid r ml mm mr lr xl lm rr yr
    have yr' := (cover y r (fun e => off y my (e ▸ mr))).resolve_right yr
    have yl' := (cover y l (fun e => off y my (e ▸ ml))).resolve_right yl
    exact noSeparatedPair sr sb cover p c pc no1 no2 hm room safe my ml mr lr yl' yr' far
  by_cases f : c.next a=c.prev b
  · exact skip a b ma mb ab xa xb f
  by_cases g : c.next b=c.prev a
  · exact skip b a mb ma (Ne.symm ab) xb xa g
  have na : c.next a≠c.next b := fun e => ab ((c.inv a ma).symm.trans ((congrArg c.prev e).trans (c.inv b mb)))
  have pa : c.prev a≠c.prev b := fun e => ab ((cyclePrev c a ma).2.symm.trans ((congrArg c.next e).trans (cyclePrev c b mb).2))
  have all : [c.next a,c.next b,c.prev a,c.prev b].Nodup := by simp [na,pa,f,g,c.diff a ma,c.diff b mb]
  exact noSeparatedPair sr sb cover p c pc no1 no2 hm room safe mx ma mb ab xa xb all

/-- For n≥2k+5, a one-short red cycle with the next two red lengths
excluded yields the desired raw partition, with no assumption on the
outside neighbourhoods. -/
theorem longRaw (H : Host V) {F R B : Graph V} {k n : Nat} (hk : 3≤k) (room : 2*k+5≤n)
    (order : H.all.length=CriticalSize n k) (s : Safe F R B n (2*k)) (c : Cycle R (n-1))
    (noNext : ¬Nonempty (Cycle R (n+1))) : (n%2=0 ∨ 3*k≤n) ∧ Nonempty (RawLarge R n k) := by
  obtain ⟨range,w,nw,lw,mw⟩ := shortCycleOutside H hk (by omega) order s c noNext
  let p : Split V (n-1) (k-1) := ⟨c.s,w,c.len,lw,c.nd,nw,mw⟩
  refine ⟨range,⟨⟨p,?_⟩⟩⟩
  intro x mx a b ma mb xa xb
  exact noTwoForLongCycle s.1 s.2.1 s.2.2.1 p c rfl
    (by rw [show n-1+1=n by omega]; exact s.2.2.2.2.1)
    (by rw [show n-1+2=n+1 by omega]; exact noNext) (by omega) (by omega)
    (by rw [show 2*(k-1)+2=2*k by omega]; exact s.2.2.2.2.2) mx ma mb xa xb
#print axioms noTwoForLongCycle
#print axioms longRaw
end A5

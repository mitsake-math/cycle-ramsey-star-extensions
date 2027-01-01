import A5Unequal
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V]
/-- This argument needs only four excluded fillers and m+6 cycle vertices;
it therefore includes large diagonal k, not just unequal target pairs. -/
theorem noTwoUnderFourGaps {R B : Graph V} (sr : Simple R) (sb : Simple B) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L m : Nat} (p : Split V L m) (c : Cycle R L) (pc : p.u=c.s)
    (no1 : ¬Nonempty (Cycle R (L+1))) (no2 : ¬Nonempty (Cycle R (L+2)))
    (hm : 2≤m) (room : m+6≤L) (g4 : Gaps B c.s p.x 4) (safe : ¬Nonempty (Cycle B (2*m+2)))
    {x a b : V} (mx : x∈p.x) (ma : a∈c.s) (mb : b∈c.s) (xa : R x a) (xb : R x b) : a=b := by
  apply Classical.byContradiction; intro ab
  have off (t : V) (mt : t∈p.x) : t∉c.s := pc ▸ (p.mem t).mp mt
  have g4' : Gaps B p.u p.x 4 := by rwa [pc]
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
      apply safe
      rw [←p.lx]
      exact bridgeThree sb g4 c.nd p.nx off (by rw [p.lx,c.len]; omega) mx my xy mi mf mj ij xi ie fj yj
    by_cases yl : B y l
    · exact close r mid l mr mm ml (Ne.symm lr) xr (sb.2 _ _ rr) (sb.2 _ _ lm) yl
    by_cases yr : B y r
    · exact close l mid r ml mm mr lr xl lm rr yr
    have yr' := (cover y r (fun e => off y my (e ▸ mr))).resolve_right yr
    have yl' := (cover y l (fun e => off y my (e ▸ ml))).resolve_right yl
    exact separatedWithGaps sr sb cover p c pc no1 no2 hm (by omega) g4' (by omega) safe my ml mr lr yl' yr' far
  by_cases f : c.next a=c.prev b
  · exact skip a b ma mb ab xa xb f
  by_cases g : c.next b=c.prev a
  · exact skip b a mb ma (Ne.symm ab) xb xa g
  have na : c.next a≠c.next b := fun e => ab ((c.inv a ma).symm.trans ((congrArg c.prev e).trans (c.inv b mb)))
  have pa : c.prev a≠c.prev b := fun e => ab ((cyclePrev c a ma).2.symm.trans ((congrArg c.next e).trans (cyclePrev c b mb).2))
  have all : [c.next a,c.next b,c.prev a,c.prev b].Nodup := by simp [na,pa,f,g,c.diff a ma,c.diff b mb]
  exact separatedWithGaps sr sb cover p c pc no1 no2 hm (by omega) g4' (by omega) safe mx ma mb ab xa xb all



omit [DecidableEq V] in
theorem gapFromTwo {R B : Graph V} (sb : Simple B) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {U X : List V} (off : ∀ x, x∈X → x∉U)
    (two : ∀ x, x∈X → ∀ a b d, a∈U → b∈U → d∈U → a≠b → a≠d → b≠d → R x a → R x b → ¬R x d) :
    Gaps B U X 4 := by
  have few (x : V) (mx : x∈X) : ∃ a b, ∀ i, i∈U ∧ R x i → i=a ∨ i=b := by
    apply atMostTwo x
    intro a b d pa pb pd ab ad bd
    exact two x mx a b d pa.1 pb.1 pd.1 ab ad bd pa.2 pb.2 pd.2
  intro x y mx my _
  obtain ⟨a,b,one⟩ := few x mx; obtain ⟨c,d,two⟩ := few y my
  refine ⟨[a,b,c,d],by simp,?_⟩
  intro i mi ni
  simp only [List.mem_cons,List.not_mem_nil,not_or] at ni
  have nox : ¬R x i := fun e => (one i ⟨mi,e⟩).elim ni.1 ni.2.1
  have noy : ¬R y i := fun e => (two i ⟨mi,e⟩).elim ni.2.2.1 ni.2.2.2.1
  exact ⟨(cover x i (fun e => off x mx (e ▸ mi))).resolve_left nox,
    sb.2 _ _ ((cover y i (fun e => off y my (e ▸ mi))).resolve_left noy)⟩

/-- On the larger diagonal k≥6, the small-outside-neighbourhood branch
of the partition proof is closed. -/
theorem diagonalSmallRaw (H : Host V) {F R B : Graph V} {k : Nat} (hk : 6≤k)
    (order : H.all.length=CriticalSize (2*k) k) (s : Safe F R B (2*k) (2*k))
    (c : Cycle R (2*k-1)) (noNext : ¬Nonempty (Cycle R (2*k+1)))
    (two : ∀ x, x∉c.s → ∀ a b d, a∈c.s → b∈c.s → d∈c.s → a≠b → a≠d → b≠d → R x a → R x b → ¬R x d) :
    Nonempty (RawLarge R (2*k) k) := by
  obtain ⟨_,w,nw,lw,mw⟩ := shortCycleOutside H (by omega) (by omega) order s c noNext
  let p : Split V (2*k-1) (k-1) := ⟨c.s,w,c.len,lw,c.nd,nw,mw⟩
  have off (x : V) (mx : x∈p.x) : x∉c.s := (mw x).mp mx
  have gap := gapFromTwo s.2.1 s.2.2.1 off (fun x mx => two x (off x mx))
  refine ⟨⟨p,?_⟩⟩
  intro x mx a b ma mb xa xb
  exact noTwoUnderFourGaps s.1 s.2.1 s.2.2.1 p c rfl
    (by rw [show 2*k-1+1=2*k by omega]; exact s.2.2.2.2.1)
    (by rw [show 2*k-1+2=2*k+1 by omega]; exact noNext) (by omega) (by omega) gap
    (by rw [show 2*(k-1)+2=2*k by omega]; exact s.2.2.2.2.2) mx ma mb xa xb
#print axioms diagonalSmallRaw
end A5


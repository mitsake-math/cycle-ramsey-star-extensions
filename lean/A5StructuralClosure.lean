import A5TouchDouble
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1900000
variable {V : Type} [DecidableEq V]
theorem orientedTouchRaw {R B : Graph V} {m : Nat} (h : DFrame R B m) (H : Host V) (ord : H.all.length=3*m+1)
    {x y a b d : V} (mx : x∈h.X) (my : y∈h.X) (nd : [a,b,d].Nodup)
    (mem : [a,b,d]⊆h.c.s) (red : ∀ i,i∈[a,b,d] → R x i) (hit : R y (h.c.next a)) :
    Nonempty (RawLarge B (2*m+2) (m+1)) := by
  have ma := mem (show a∈[a,b,d] by simp)
  have mb := h.c.inside a ma
  have hr := red a (by simp)
  have xy : x≠y := fun eq => noConsecutiveExternal h.sr h.c (by have := h.hm;omega) h.no1 (h.off _ my) ma (eq ▸ hr) hit
  by_cases other : ∃ t,t∈h.c.s ∧ R y t ∧ t≠h.c.next a
  · obtain ⟨e,me,re,eb⟩ := other
    have two := secondAtMostTwo h mx my xy nd mem red hit
    apply False.elim (touchingDouble h mx my xy nd mem red hit me re (Ne.symm eb) _)
    intro t mt rt
    by_cases eq : t=h.c.next a; exact .inl eq
    apply Or.inr; apply Classical.byContradiction; intro te
    apply two (h.c.next a) e t (by simp [Ne.symm eb,Ne.symm eq,Ne.symm te])
      (by intro i mi; simp at mi; rcases mi with rfl|rfl|rfl <;> assumption)
      (by intro i mi; simp at mi; rcases mi with rfl|rfl|rfl <;> assumption)
  exact touchingSingleton h H ord mx my xy nd mem red hit
    (fun t mt rt => Classical.byContradiction (fun ne => other ⟨t,mt,rt,ne⟩))

theorem touchingProved (H : Host V) {F : Graph V} {k : Nat} (hk : 4≤k) (order : H.all.length=CriticalSize (2*k) k) :
    TouchingInput F k := by
  intro R B s c ban triple
  obtain ⟨x,a,b,d,ox,ma,mb,md,ab,ad,bd,xa,xb,xd,y,p,oy,mp,xp,hit⟩ := triple
  obtain ⟨u,v,nd,all⟩ := anchorThree (P:=fun i => i∈c.s ∧ R x i) (t:=p) (a:=a) (b:=b) (d:=d)
    (by simp [ab,ad,bd]) (by intro i mi; simp at mi; rcases mi with rfl|rfl|rfl <;> exact ⟨by assumption,by assumption⟩) ⟨mp,xp⟩
  right
  cases k with
  | zero => omega
  | succ m =>
    have hc : 2*(m+1)-1=2*m+1 := by omega
    let cs : Cycle R (2*m+1) := hc ▸ c
    have cast {n t : Nat} (z : Cycle R n) (e : n=t) :
        let z' : Cycle R t := e ▸ z; z'.s=z.s ∧ z'.next=z.next ∧ z'.prev=z.prev := by subst t; exact ⟨rfl,rfl,rfl⟩
    have eq := cast c hc
    change cs.s=c.s ∧ cs.next=c.next ∧ cs.prev=c.prev at eq
    obtain ⟨X,nx,lx,iff⟩ := outside H c.nd
    have sz : H.all.length=3*m+1 := by
      have par : (2*(m+1))%2=0 := by omega
      simp [CriticalSize,par] at order; omega
    have cc := c.len
    let h : DFrame R B m := ⟨s.1,s.2.1,s.2.2.1,by omega,cs,fun t => ban _ (by omega) (.inl t),
      fun t => ban _ (by omega) (.inl t),fun t => ban _ (by omega) (.inr t),X,nx,by omega,
      fun i mi => by rw [eq.1]; exact (iff i).mp mi⟩
    have mem : [p,u,v]⊆h.c.s := fun i mi => by change i∈cs.s; rw [eq.1];exact (all i mi).1
    have red : ∀ i,i∈[p,u,v] → R x i := fun i mi => (all i mi).2
    have outx := (iff x).mpr ox;have outy := (iff y).mpr oy
    have raw : Nonempty (RawLarge B (2*m+2) (m+1)) := by
      rcases hit with forward|backward
      · exact orientedTouchRaw h H sz outx outy nd mem red (by change R y (cs.next p);rwa [eq.2.1])
      exact orientedTouchRaw h.reverse H sz outx outy nd mem red (by change R y (cs.prev p);rwa [eq.2.2])
    simpa only [Nat.mul_succ] using raw

/-- Full A5 main formula from precisely four named classical graph inputs.
No structural classification, extremal partition, path or ordinary
star-extension bound is an assumption of this theorem. -/
theorem mainFromClassical (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (br : BrandtInput V) (eg : EGInput V) (ram : EvenRamseyInput V) (fls : ComplementCircInput V) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) := by
  apply mainFromClassicalAndTouching H sf hk hn order br eg ram fls
  intro eq h;subst n; exact touchingProved H h order

/-- Independently usable unconditional constructive partition theorem:
a longest red (2k-1)-cycle suffices for the entire equal-target classification. -/
theorem partitionFromLongest (H : Host V) {R B F : Graph V} {k : Nat} (hk : 4≤k) (order : H.all.length=CriticalSize (2*k) k)
    (s : Safe F R B (2*k) (2*k)) (c : Cycle R (2*k-1)) (ban : ∀ L,2*k≤L → ¬Mono R B L) :
    Nonempty (RawLarge R (2*k) k) ∨ Nonempty (RawLarge B (2*k) k) := by
  have rest := tripleFromTouching H (F:=F) hk order (touchingProved H hk order)
  by_cases large : ∃ t : Cycle R (2*k-1), ExternalTriple t
  · obtain ⟨t,trip⟩ := large; exact rest R B s t ban trip
  have small : ∀ t : Cycle R (2*k-1), ¬ExternalTriple t := fun t tr => large ⟨t,tr⟩
  have no : ¬Nonempty (Cycle R (2*k+1)) := fun u => ban _ (by omega) (.inl u)
  by_cases four : k=4
  · subst k; exact .inl (k4SmallRaw H order s c no small)
  by_cases five : k=5
  · subst k; exact .inl (k5SmallRaw H order s c no
      (fun x ox a b d ma mb md ab ad bd xa xb xd => small c ⟨x,a,b,d,ox,ma,mb,md,ab,ad,bd,xa,xb,xd⟩))
  exact .inl (diagonalSmallRaw H (by omega) order s c no
      (fun x ox a b d ma mb md ab ad bd xa xb xd => small c ⟨x,a,b,d,ox,ma,mb,md,ab,ad,bd,xa,xb,xd⟩))
#print axioms orientedTouchRaw
#print axioms touchingProved
#print axioms partitionFromLongest
#print axioms mainFromClassical
#check mainFromClassical
end A5

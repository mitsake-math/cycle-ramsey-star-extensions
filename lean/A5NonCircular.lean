import A5FullStar
namespace A5
variable {V : Type}
def DiagAt (V : Type) (k : Nat) := ∀H : Host V, ∀G : Graph V,Simple G → 3*k-1≤H.all.length →
  Mono G (ComplementGraph G) (2*k)
def EvenAt (V : Type) (k : Nat) := ∀H : Host V, ∀G : Graph V,Simple G → ∀q,q%2=0 → 2*k≤q →
  q+k-1≤H.all.length → Nonempty (Cycle G q) ∨ Nonempty (Cycle (ComplementGraph G) (2*k))

theorem evenAtFromDiag [DecidableEq V] (br : BrandtInput V) {k : Nat} (hk : 3≤k)
    (dg : DiagAt V k) : EvenAt V k := by
  intro H G sg q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro even le size
    by_cases red : Nonempty (Cycle G q)
    · exact .inl red
    by_cases blue : Nonempty (Cycle (ComplementGraph G) (2*k))
    · exact .inr blue
    exfalso
    have safe := ordinarySafe sg red blue
    by_cases eq : q=2*k
    · subst q;exact (dg H G sg (by omega)).elim red blue
    have short : Nonempty (Cycle G (q-2)) := (ih (q-2) (by omega) (by omega) (by omega) (by omega)).resolve_right blue
    have more := noNextEven br hk even le safe
    have step (n : Nat) (lo : 2*k≤n) (upper : n+k≤H.all.length) (c : Cycle G n)
        (no2 : ¬Nonempty (Cycle G (n+2))) : Nonempty (Cycle G (n+1)) := by
      apply Classical.byContradiction;intro no
      obtain ⟨w,nw,lw,off⟩ := outside H c.nd
      have len := c.len
      exact blue (alternatingBlueCycle sg safe.2.1 safe.2.2.1 hk lo c no no2 nw (fun t mt => (off t).mp mt) (by omega))
    obtain ⟨c⟩ := short
    have h := step (q-2) (by omega) (by omega) c (by rwa [show q-2+2=q by omega])
    rw [show q-2+1=q-1 by omega] at h
    obtain ⟨c'⟩ := h
    have h' := step (q-1) (by omega) (by omega) c' (by rwa [show q-1+2=q+1 by omega])
    exact red (by rwa [show q-1+1=q by omega] at h')

theorem diagonalUpperFromPrevious [DecidableEq V] (H : Host V) {k : Nat} (hk : 4≤k)
    (order : H.all.length=CriticalSize (2*k) k) (br : BrandtInput V) (prev : PreviousRam H (k-1))
    {d : Nat} (att : Attains (fun _ _ : V => False) (2*k) (2*k) d) : d≤k+2 := by
  let F : Graph V:=fun _ _ => False
  have sf : Simple F:=⟨fun _ e=>e,fun _ _ e=>e⟩
  have raw : PartitionStart F (2*k) k := by
    intro R B s;refine .inr ⟨.inl (by omega),?_⟩
    exact (diagonalFromPrevious H hk order br prev F R B s).imp id (fun h=>⟨rfl,h⟩)
  have main:=(mainFromGeneralPartition H sf (by omega : 3≤k) (by omega : 2*k≤2*k) order (fun _ => raw)).2 (by omega)
  have n : H.all.length=3*k-2 := by
    have par : (2*k)%2=0 := by omega
    simp [CriticalSize,par] at order;omega
  obtain ⟨z,_,_⟩:=fresh (bans:=[]) H.nd (by simp;omega)
  have possible : Feasible F (2*k) k := (feasibleIffStar z).mpr ⟨d,att⟩
  have rank:=main.1.mp possible
  have tiers:=main.2.2 (by omega) rank
  have low : SmallSupport F (2*k-1) := ⟨H.all,H.nd,by omega,fun _ _ _ e=>e⟩
  exact (tiers.1 low).2 d att

/-- Simultaneous induction: the preceding shorter even Ramsey theorem supplies
the near-critical circumference input; the star bound then proves the next
diagonal Ramsey theorem by deleting a vertex. All finite sizes strictly
decrease at the recursive calls in the short-target parameter. -/
theorem diagonalRamseyInduction (k : Nat) (hk : 3≤k) (br : ∀m,m≤3*k-2 → BrandtInput (Fin m)) (V : Type) :
    DiagAt V k := by
  induction k using Nat.strongRecOn generalizing V with
  | ind k ih =>
    intro H G sg room
    by_cases yes : Mono G (ComplementGraph G) (2*k)
    · exact yes
    exfalso
    have red : ¬Nonempty (Cycle G (2*k)):=fun h=>yes (.inl h)
    have blue : ¬Nonempty (Cycle (ComplementGraph G) (2*k)):=fun h=>yes (.inr h)
    let m:=3*k-2
    have s : m+1≤H.all.length := by dsimp [m];omega
    have star:=fullStarOfAvoid H sg s (by omega) red blue
    let old:=finiteHost m
    have sz : old.all.length=m:=List.length_finRange
    by_cases base:k=3
    · subst k
      have b:=SixCert.ordinarySixProved old (by rw [sz]) m star
      change 7≤5 at b;omega
    have kn : 4≤k:=by omega
    have prevDiag:=ih (k-1) (by omega) (by omega) (fun t ht => br t (by omega)) (Fin m)
    have ram:=evenAtFromDiag (br m (Nat.le_refl _)) (by omega : 3≤k-1) prevDiag
    have prev : PreviousRam old (k-1) :=by
      intro D sd;apply ram old D sd _ (by omega) (by omega)
      rw [sz];dsimp [m];omega
    have order : old.all.length=CriticalSize (2*k) k :=by
      have even : (2*k)%2=0:=by omega
      rw [sz];simp [CriticalSize,even,m];omega
    have impossible:=diagonalUpperFromPrevious old kn order (br m (Nat.le_refl _)) prev star
    dsimp [m] at impossible;omega
#print axioms diagonalUpperFromPrevious
#print axioms diagonalRamseyInduction
end A5



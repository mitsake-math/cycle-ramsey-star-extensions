import A5SevenSmall
namespace A5
variable {V : Type} [DecidableEq V]
/-- The outstanding equal-length case is exactly the existence of an
exterior vertex with three distinctly witnessed red neighbours on a
longest red cycle. The reversed colouring is covered by the same input. -/
def TriplePartitionInput (F : Graph V) (k : Nat) := ∀ R B, Safe F R B (2*k) (2*k) →
    ∀ c : Cycle R (2*k-1), (∀ L, 2*k≤L → ¬Mono R B L) → ExternalTriple c →
    Nonempty (RawLarge R (2*k) k) ∨ Nonempty (RawLarge B (2*k) k)

theorem diagonalFromTriple (br : BrandtInput V) (fls : ComplementCircInput V) (H : Host V) {F : Graph V}
    {k : Nat} (hk : 4≤k) (ord : H.all.length=CriticalSize (2*k) k) (rest : TriplePartitionInput F k) : DiagonalPartition F k := by
  have solve (R B : Graph V) (s : Safe F R B (2*k) (2*k)) (c : Cycle R (2*k-1)) (ban : ∀ L, 2*k≤L → ¬Mono R B L) :
      Nonempty (RawLarge R (2*k) k) ∨ Nonempty (RawLarge B (2*k) k) := by
    by_cases someGood : ∃ h : Cycle R (2*k-1), ExternalTriple h
    · obtain ⟨h,t⟩ := someGood; exact rest R B s h ban t
    have small (d : Cycle R (2*k-1)) : ¬ ExternalTriple d := fun t => someGood ⟨d,t⟩
    have noNext : ¬Nonempty (Cycle R (2*k+1)) := fun h => ban _ (by omega) (.inl h)
    by_cases four : k=4
    · subst k; exact .inl (k4SmallRaw H ord s c noNext small)
    by_cases five : k=5
    · subst k; exact .inl (k5SmallRaw H ord s c noNext
        (fun x ox a b d ma mb md ab ad bd xa xb xd => small c ⟨x,a,b,d,ox,ma,mb,md,ab,ad,bd,xa,xb,xd⟩))
    exact .inl (diagonalSmallRaw H (by omega) ord s c noNext
      (fun x ox a b d ma mb md ab ad bd xa xb xd => small c ⟨x,a,b,d,ox,ma,mb,md,ab,ad,bd,xa,xb,xd⟩))
  intro R B s
  obtain ⟨m,ban⟩ := diagonalNearCycle br fls H (by omega) ord s
  rcases m with red|blue
  · exact red.elim (fun c => solve R B s c ban)
  exact (blue.elim (fun c => solve B R (swapSafe s) c (fun L le h => ban L le (Or.symm h)))).symm

/-- Conditional on four named classical graph theorems and the single
remaining diagonal branch, without a structural partition input for
any unequal pair or any small-neighbourhood case. -/
theorem mainFromClassicalAndTriple (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (br : BrandtInput V) (eg : EGInput V) (ram : EvenRamseyInput V) (fls : ComplementCircInput V)
    (diagonal : n=2*k → 4≤k → TriplePartitionInput F k) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) := by
  apply mainFromCycleInputs H sf hk hn order
  · intro strict; exact nearFromClassical br eg ram H hk strict order
  intro eq four; subst n; exact diagonalFromTriple br fls H four order (diagonal rfl four)
#print axioms diagonalFromTriple
#print axioms mainFromClassicalAndTriple
#check mainFromClassicalAndTriple
end A5

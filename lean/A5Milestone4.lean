import A5DiagonalCycle
namespace A5
variable {V : Type} [DecidableEq V]
def ExternalTriple {R : Graph V} {L : Nat} (c : Cycle R L) :=
  ∃ x a b d, x∉c.s ∧ a∈c.s ∧ b∈c.s ∧ d∈c.s ∧ a≠b ∧ a≠d ∧ b≠d ∧ R x a ∧ R x b ∧ R x d
def DiagonalHard (F : Graph V) (k : Nat) := ∀ R B, Safe F R B (2*k) (2*k) →
    ∀ c : Cycle R (2*k-1), (∀ L, 2*k≤L → ¬Mono R B L) → (k≤5 ∨ ExternalTriple c) →
    Nonempty (RawLarge R (2*k) k) ∨ Nonempty (RawLarge B (2*k) k)

theorem diagonalFromHard (br : BrandtInput V) (fls : ComplementCircInput V) (H : Host V) {F : Graph V}
    {k : Nat} (hk : 4≤k) (ord : H.all.length=CriticalSize (2*k) k) (rest : DiagonalHard F k) : DiagonalPartition F k := by
  have solve (R B : Graph V) (s : Safe F R B (2*k) (2*k)) (c : Cycle R (2*k-1)) (ban : ∀ L, 2*k≤L → ¬Mono R B L) :
      Nonempty (RawLarge R (2*k) k) ∨ Nonempty (RawLarge B (2*k) k) := by
    by_cases hard : k≤5 ∨ ExternalTriple c
    · exact rest R B s c ban hard
    have six : 6≤k := by by_cases le : k≤5; exact False.elim (hard (.inl le)); omega
    exact .inl (diagonalSmallRaw H six ord s c (fun h => ban _ (by omega) (.inl h))
      (fun x ox a b d ma mb md ab ad bd xa xb xd => hard (.inr ⟨x,a,b,d,ox,ma,mb,md,ab,ad,bd,xa,xb,xd⟩)))
  intro R B s
  obtain ⟨m,ban⟩ := diagonalNearCycle br fls H (by omega) ord s
  rcases m with red|blue
  · exact red.elim (fun c => solve R B s c ban)
  exact (blue.elim (fun c => solve B R (swapSafe s) c (fun L le h => ban L le (Or.symm h)))).symm

/-- Fully checked reduction to four explicit classical graph results
and the stated outstanding diagonal structural branch. The former are
parameters identifying trusted statements that would still need Lean proofs. -/
theorem mainFromClassicalAndHardDiagonal (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (br : BrandtInput V) (eg : EGInput V) (ram : EvenRamseyInput V) (fls : ComplementCircInput V)
    (diagonal : n=2*k → 4≤k → DiagonalHard F k) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) := by
  apply mainFromCycleInputs H sf hk hn order
  · intro strict; exact nearFromClassical br eg ram H hk strict order
  intro eq four; subst n; exact diagonalFromHard br fls H four order (diagonal rfl four)
#print axioms diagonalFromHard
#print axioms mainFromClassicalAndHardDiagonal
#check mainFromClassicalAndHardDiagonal
end A5

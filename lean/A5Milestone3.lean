import A5Latest
import A5DiagonalSmall
namespace A5
variable {V : Type} [DecidableEq V]

def NearCycleInput (F : Graph V) (n k : Nat) :=
  ∀ R B, Safe F R B n (2*k) → (n%2=1 → ¬BipartiteOn R ∧ ¬BipartiteOn B) →
    Nonempty (Cycle R (n-1)) ∧ ¬Nonempty (Cycle R (n+1))

def DiagonalPartition (F : Graph V) (k : Nat) := ∀ R B, Safe F R B (2*k) (2*k) →
    Nonempty (RawLarge R (2*k) k) ∨ Nonempty (RawLarge B (2*k) k)

/-- No partition classification is assumed for unequal lengths. What
remains is isolated in the two explicit, non-axiomatic arguments. -/
theorem mainFromCycleInputs (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (unequal : 2*k<n → NearCycleInput F n k)
    (diagonal : n=2*k → 4≤k → DiagonalPartition F k) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) := by
  apply mainFromResidual H sf hk hn order
  intro big R B safe hard
  by_cases eq : n=2*k
  · subst n
    have r := diagonal rfl (by omega) R B safe
    exact ⟨.inl (by omega),r.imp_right (fun h => ⟨rfl,h⟩)⟩
  have strict : 2*k<n := by omega
  obtain ⟨⟨c⟩,no⟩ := unequal strict R B safe hard
  obtain ⟨par,raw⟩ := unequalRaw H hk strict order safe c no
  exact ⟨par,.inl raw⟩
#print axioms mainFromCycleInputs
#check mainFromCycleInputs
end A5

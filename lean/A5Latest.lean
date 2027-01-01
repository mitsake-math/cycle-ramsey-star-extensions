import A5ClosedSix
import A5ShortCycle
namespace A5
variable {V : Type} [DecidableEq V]

theorem mainFromResidual (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (general : 7 ≤ n → ResidualPartition F n k) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) := by
  exact mainFromGeneralPartition H sf hk hn order (fun h => startFromResidual H hk hn order (general h))

#print axioms mainFromResidual
#check mainFromResidual
end A5

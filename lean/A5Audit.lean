import A5Six
import A5RawSix
namespace A5
variable {V : Type} [DecidableEq V]
theorem mainFromRawPartitions (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (general : 7 ≤ n → PartitionStart F n k)
    (diagonal : n = 6 → ¬Single F → SixStart F) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) := by
  apply mainConditional H sf hk hn order
  refine ⟨fun big => partitionFromStart hk hn big (general big),
    fun eq no => sixPartitionFromStart (diagonal eq no),?_⟩
  intro eq _
  have ek : k=3 := by omega
  subst n k
  exact SixCert.ordinarySixProved H order
#print axioms mainFromRawPartitions
#print axioms typeIFromSingleInside
#print axioms sixTripleFromPath
#check mainFromRawPartitions
end A5

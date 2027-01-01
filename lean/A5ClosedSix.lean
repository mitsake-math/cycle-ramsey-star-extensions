import A5SevenCert
import A5SevenBridge
import A5Audit
namespace A5
variable {V : Type} [DecidableEq V]

theorem sevenRawPartition (H : Host V) (order : H.all.length = 7) (F : Graph V) : SixStart F :=
  SevenCert.reduceSeven H order (fun {p} h => SevenCert.impossible (p:=p) h) F

theorem mainFromGeneralPartition (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (general : 7 ≤ n → PartitionStart F n k) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) := by
  apply mainFromRawPartitions H sf hk hn order general
  intro eq _
  have ek : k=3 := by omega
  subst n k
  exact sevenRawPartition H order F

/-- On a seven-vertex host, the diagonal (6,6) feasibility and all tiers
are unconditional in the graph-theoretic sense. No partition input remains. -/
theorem sixDiagonalComplete (H : Host V) {F : Graph V} (sf : Simple F)
    (order : H.all.length=7) :
    (Feasible F 6 3 ↔ RankTest F 4) ∧ (RankTest F 4 → Tiers F 6 3) := by
  have h := (mainFromGeneralPartition H sf (k := 3) (n := 6) (by decide) (by decide) order (by omega)).2 (by decide)
  exact ⟨h.1,h.2.2 (fun h => (by decide : 6%2≠1) h.1)⟩

#print axioms sevenRawPartition
#print axioms mainFromGeneralPartition
#print axioms sixDiagonalComplete
#check sixDiagonalComplete
end A5


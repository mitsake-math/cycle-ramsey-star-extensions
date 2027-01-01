import A5Cumulative
import A5HFSComplete
namespace A5.HFS
variable {V:Type} [DecidableEq V]
theorem mainUnconditional (H:Host V){F:Graph V}(sf:Simple F){k n:Nat}(hk:3≤k)(hn:2*k≤n)(order:H.all.length=CriticalSize n k):
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) :=
    mainFromHFSFive hfsFiveCertified H sf hk hn order
#print axioms mainUnconditional
end A5.HFS

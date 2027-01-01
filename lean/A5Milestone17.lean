import A5CompactTight
import A5AppendixSmall
import A5PartitionDisjoint
import A5TrueWeight
import A5MatchingExtremum
namespace A5.Fib
theorem matchingFeasibleExtremumSmall {k n p:Nat} (hk:3≤k) (hn:2*k≤n) (pp:1≤p) (pk:p≤k)
    (region:¬(n%2=1 ∧ n<3*k)) (sz:n-1+(k-1)≤14) :
    let m:=k-1
    let j:=max 1 (2*p-2-m)
    let N:=n-1+m
    let E:=pairsN (m-j+2)+j
    (∀F:Graph (Fin N),Simple F → Feasible F n k → MatchingSlots F p → edgeCount F (finiteHost N).all≤E) ∧
    (∃F:Graph (Fin N),Simple F ∧ Feasible F n k ∧ Nonempty (MatchingSlots F p) ∧ edgeCount F (finiteHost N).all=E) :=
  matchingFeasibleExtremum hk hn pp pk region (penultimateFourteen (finiteHost _) (by
    change (List.finRange _).length≤14;simpa using sz))
#print axioms matchingFeasibleExtremumSmall
end A5.Fib

namespace A5
variable {V:Type} [DecidableEq V]
theorem mainFromTightSkip (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (pen : TightSkipInput V) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) :=
  mainFromPenultimate H sf hk hn order (penultimateFromTightSkip pen)
#print axioms mainFromTightSkip
end A5

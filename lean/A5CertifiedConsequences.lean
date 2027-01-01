import A5CertifiedMain
namespace A5
variable {V:Type} [DecidableEq V]
theorem ordinaryOrderUnconditional {n k:Nat}(hk:3≤k)(hn:2*k≤n):OrdinaryCritical n (2*k) (CriticalSize n k):=
  ordinaryCycleOrderFromPenultimate hk hn HFS.hfsPenultimateCertified
theorem ordinaryStarUnconditional (H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(order:H.all.length=CriticalSize n k):
  Maximum (fun (_ _:V)=>False) n (2*k) (if n%2=1 ∧ n≤3*k then 2*k else k+2):=
  ordinaryMaximumFromPenultimate H hk hn order HFS.hfsPenultimateCertified
namespace Fib
theorem matchingUnconditional {k n p:Nat} (hk:3≤k) (hn:2*k≤n) (pp:1≤p) (pk:p≤k)
    (region:¬(n%2=1 ∧ n<3*k)) :
    let m:=k-1
    let j:=max 1 (2*p-2-m)
    let N:=n-1+m
    let E:=pairsN (m-j+2)+j
    (∀F:Graph (Fin N),Simple F → Feasible F n k → MatchingSlots F p → edgeCount F (finiteHost N).all≤E) ∧
    (∃F:Graph (Fin N),Simple F ∧ Feasible F n k ∧ Nonempty (MatchingSlots F p) ∧ edgeCount F (finiteHost N).all=E) := matchingFeasibleExtremum hk hn pp pk region HFS.hfsPenultimateCertified
#print axioms matchingUnconditional
end Fib
#print axioms ordinaryOrderUnconditional
#print axioms ordinaryStarUnconditional
end A5

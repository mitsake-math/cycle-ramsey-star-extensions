import A5MatchingWitness
namespace A5
namespace Fib
/-- Rank-admissible extremum, quantified over ALL prescribed graphs on
the labelled ordinary host; both the upper bound and a realizing graph. -/
theorem matchingRankExtremum {k n p:Nat} (hk:3≤k) (hn:2*k≤n) (pp:1≤p) (pk:p≤k) :
    let m:=k-1
    let j:=max 1 (2*p-2-m)
    let N:=n-1+m
    let E:=pairsN (m-j+2)+j
    (∀F:Graph (Fin N),Simple F → RankTest F (n-2) → MatchingSlots F p → edgeCount F (finiteHost N).all≤E) ∧
    (∃F:Graph (Fin N),Simple F ∧ RankTest F (n-2) ∧ Nonempty (MatchingSlots F p) ∧ edgeCount F (finiteHost N).all=E) :=by
  intro m j N E
  have jm: j≤m:=by dsimp [j,m];omega
  have jp:1≤j:=Nat.le_max_left ..
  let c:=m-j+2
  have cb:2≤c:=by dsimp [c];omega
  have count:c+j=m+2:=by dsimp [c];omega
  have fit:2*j+c≤N:=by dsimp [N,m] at *;omega
  have room:2*p≤2*j+c:=by dsimp [c,j,m];omega
  refine ⟨fun F sf rank M=>matchingEdgeUpper (finiteHost N) sf hk hn (by exact List.length_finRange) rank M,?_⟩
  exact ⟨FinExample N c j,finExampleSimple ..,exampleRank jp cb count fit rfl (by omega),exampleMatching fit room,finExampleCount fit⟩

theorem matchingFeasibleExtremum {k n p:Nat} (hk:3≤k) (hn:2*k≤n) (pp:1≤p) (pk:p≤k)
    (region:¬(n%2=1 ∧ n<3*k)) (pen:DensePenultimateInput (Fin (n-1+(k-1)))) :
    let m:=k-1
    let j:=max 1 (2*p-2-m)
    let N:=n-1+m
    let E:=pairsN (m-j+2)+j
    (∀F:Graph (Fin N),Simple F → Feasible F n k → MatchingSlots F p → edgeCount F (finiteHost N).all≤E) ∧
    (∃F:Graph (Fin N),Simple F ∧ Feasible F n k ∧ Nonempty (MatchingSlots F p) ∧ edgeCount F (finiteHost N).all=E) :=by
  intro m j N E
  let H:=finiteHost N
  have order:H.all.length=n-1+(k-1):=List.length_finRange
  have crit:H.all.length=CriticalSize n k:=by rw [order];unfold CriticalSize;split <;> omega
  obtain ⟨upper,F,sf,rk,M,eq⟩:=matchingRankExtremum hk hn pp pk
  refine ⟨fun D sd fe ms=>upper D sd (((mainFromPenultimate H sd hk hn crit pen).2 region).1.mp fe) ms,?_⟩
  exact ⟨F,sf,feasibleOfRank H sf hk hn order rk,M,eq⟩
#print axioms matchingRankExtremum
#print axioms matchingFeasibleExtremum
end Fib
end A5


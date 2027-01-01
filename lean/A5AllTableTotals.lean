import A5OddBelowTotals
import A5BridgeSixCard
namespace A5.Components
theorem bridgeEvalFive(N:Nat):bRankG N 5=evalRank referenceB N 5:=by
  apply bridgeEval referenceB 6 _ N 5 (by decide);intro i lo hi
  have cases:i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6:=by omega
  rcases cases with e|e|e|e|e|e <;> subst i
  · exact bridgeSmall.1
  · exact bridgeSmall.2.1
  · exact bridgeSmall.2.2.1
  · exact bridgeSmall.2.2.2.1
  · exact bridgeSmall.2.2.2.2
  · exact bridgeSix
/-- Exact total number of distinct feasible labelled prescriptions in every row;
this does not assert their full split into degree bins. -/
theorem allTwelveRowTotals:
    FeasibleCard 6 3 7 2192 ∧ FeasibleCard 7 3 10 46 ∧ FeasibleCard 8 3 9 10579 ∧ FeasibleCard 9 3 10 20266 ∧
    FeasibleCard 10 3 11 36356 ∧ FeasibleCard 11 3 12 61832 ∧ FeasibleCard 8 4 10 348391 ∧ FeasibleCard 10 4 12 1492877 ∧
    FeasibleCard 9 4 14 92 ∧ FeasibleCard 11 4 14 92 ∧ FeasibleCard 12 4 14 5037579 ∧ FeasibleCard 10 5 13 83112823:=by
  obtain ⟨a,c,d,e,f,g,h,k⟩:=eightRegularTotals
  refine ⟨a,?_,c,d,e,f,g,h,?_,?_,k,?_⟩
  · exact oddBelowFeasible (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact oddBelowFeasible (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact oddBelowFeasible (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact feasibleFromValues (by decide) (by decide) (by decide +kernel) (by decide) (bridgeEvalFive _) numbers10x5
#print axioms allTwelveRowTotals
end A5.Components

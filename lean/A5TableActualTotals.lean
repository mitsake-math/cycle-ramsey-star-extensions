import A5RankCache2
namespace A5.Components
theorem numbers6x3:lowNumber 7 3+(rankG 7 3-evalRank referenceB 7 3)=2192:=by
  change (rankG 7 0+(rankG 7 1+(rankG 7 2+(0))))+(rankG 7 3-evalRank referenceB 7 3)=2192;rw [cOrd7x0,cOrd7x1,cOrd7x2,cOrd7x3,bOrd7x3]
theorem numbers8x3:lowNumber 9 3+(rankG 9 3-evalRank referenceB 9 3)=10579:=by
  change (rankG 9 0+(rankG 9 1+(rankG 9 2+(0))))+(rankG 9 3-evalRank referenceB 9 3)=10579;rw [cOrd9x0,cOrd9x1,cOrd9x2,cOrd9x3,bOrd9x3]
theorem numbers9x3:lowNumber 10 3+(rankG 10 3-evalRank referenceB 10 3)=20266:=by
  change (rankG 10 0+(rankG 10 1+(rankG 10 2+(0))))+(rankG 10 3-evalRank referenceB 10 3)=20266;rw [cOrd10x0,cOrd10x1,cOrd10x2,cOrd10x3,bOrd10x3]
theorem numbers10x3:lowNumber 11 3+(rankG 11 3-evalRank referenceB 11 3)=36356:=by
  change (rankG 11 0+(rankG 11 1+(rankG 11 2+(0))))+(rankG 11 3-evalRank referenceB 11 3)=36356;rw [cOrd11x0,cOrd11x1,cOrd11x2,cOrd11x3,bOrd11x3]
theorem numbers11x3:lowNumber 12 3+(rankG 12 3-evalRank referenceB 12 3)=61832:=by
  change (rankG 12 0+(rankG 12 1+(rankG 12 2+(0))))+(rankG 12 3-evalRank referenceB 12 3)=61832;rw [cOrd12x0,cOrd12x1,cOrd12x2,cOrd12x3,bOrd12x3]
theorem numbers8x4:lowNumber 10 4+(rankG 10 4-evalRank referenceB 10 4)=348391:=by
  change (rankG 10 0+(rankG 10 1+(rankG 10 2+(rankG 10 3+(0)))))+(rankG 10 4-evalRank referenceB 10 4)=348391;rw [cOrd10x0,cOrd10x1,cOrd10x2,cOrd10x3,cOrd10x4,bOrd10x4]
theorem numbers10x4:lowNumber 12 4+(rankG 12 4-evalRank referenceB 12 4)=1492877:=by
  change (rankG 12 0+(rankG 12 1+(rankG 12 2+(rankG 12 3+(0)))))+(rankG 12 4-evalRank referenceB 12 4)=1492877;rw [cOrd12x0,cOrd12x1,cOrd12x2,cOrd12x3,cOrd12x4,bOrd12x4]
theorem numbers12x4:lowNumber 14 4+(rankG 14 4-evalRank referenceB 14 4)=5037579:=by
  change (rankG 14 0+(rankG 14 1+(rankG 14 2+(rankG 14 3+(0)))))+(rankG 14 4-evalRank referenceB 14 4)=5037579;rw [cOrd14x0,cOrd14x1,cOrd14x2,cOrd14x3,cOrd14x4,bOrd14x4]
theorem numbers10x5:lowNumber 13 5+(rankG 13 5-evalRank referenceB 13 5)=83112823:=by
  change (rankG 13 0+(rankG 13 1+(rankG 13 2+(rankG 13 3+(rankG 13 4+(0))))))+(rankG 13 5-evalRank referenceB 13 5)=83112823;rw [cOrd13x0,cOrd13x1,cOrd13x2,cOrd13x3,cOrd13x4,cOrd13x5,bOrd13x5]
theorem eightRegularTotals:FeasibleCard 6 3 7 2192 ∧ FeasibleCard 8 3 9 10579 ∧ FeasibleCard 9 3 10 20266 ∧ FeasibleCard 10 3 11 36356 ∧ FeasibleCard 11 3 12 61832 ∧ FeasibleCard 8 4 10 348391 ∧ FeasibleCard 10 4 12 1492877 ∧ FeasibleCard 12 4 14 5037579:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact feasibleFromValues (by decide) (by decide) (by decide +kernel) (by decide) (bridgeEvalSmall _ _ (by decide)) (numbers6x3)
  · exact feasibleFromValues (by decide) (by decide) (by decide +kernel) (by decide) (bridgeEvalSmall _ _ (by decide)) (numbers8x3)
  · exact feasibleFromValues (by decide) (by decide) (by decide +kernel) (by decide) (bridgeEvalSmall _ _ (by decide)) (numbers9x3)
  · exact feasibleFromValues (by decide) (by decide) (by decide +kernel) (by decide) (bridgeEvalSmall _ _ (by decide)) (numbers10x3)
  · exact feasibleFromValues (by decide) (by decide) (by decide +kernel) (by decide) (bridgeEvalSmall _ _ (by decide)) (numbers11x3)
  · exact feasibleFromValues (by decide) (by decide) (by decide +kernel) (by decide) (bridgeEvalSmall _ _ (by decide)) (numbers8x4)
  · exact feasibleFromValues (by decide) (by decide) (by decide +kernel) (by decide) (bridgeEvalSmall _ _ (by decide)) (numbers10x4)
  · exact feasibleFromValues (by decide) (by decide) (by decide +kernel) (by decide) (bridgeEvalSmall _ _ (by decide)) (numbers12x4)
#print axioms eightRegularTotals
end A5.Components

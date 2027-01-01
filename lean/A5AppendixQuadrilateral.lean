import A5QuadrilateralSixStar
import A5QuadrilateralStarUpper
import A5QuadrilateralStarWitness
namespace A5.Quad
variable {V:Type} [DecidableEq V]
theorem quadrilateralStar (H:Host V){n:Nat}(hn:6≤n)(eq:H.all.length=n):
    Maximum (fun (_ _:V)=>False) n 4 4:=by
  refine ⟨fourStar H hn eq,?_⟩
  intro d a
  by_cases six:n=6
  · exact App.quadSixStarUpper H (eq.trans six) (six ▸ a)
  exact highStarUpper H (by omega) eq a
theorem quadrilateralOrder (n:Nat)(hn:6≤n):OrdinaryCritical n 4 n:=
  ordinaryCriticalOfStar (by omega) (by decide) (by omega : 4<n)
    (quadrilateralStar (finiteHost n) hn List.length_finRange)
theorem appendixQuadrilateral (H:Host V){n:Nat}(hn:6≤n)(eq:H.all.length=n)
    {F:Graph V}(sf:Simple F):
    ((∃R B,Safe F R B n 4) ↔ MatchingPlusPath F) ∧
    Maximum (fun (_ _:V)=>False) n 4 4 ∧ OrdinaryCritical n 4 n :=
  ⟨quadrilateralFeasible H sf hn eq,quadrilateralStar H hn eq,quadrilateralOrder n hn⟩
#print axioms quadrilateralStar
#print axioms quadrilateralOrder
#print axioms appendixQuadrilateral
end A5.Quad

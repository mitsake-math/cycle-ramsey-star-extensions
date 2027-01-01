import A5OrbitSize
import A5OrbitDegrees10x8
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 150000
set_option maxHeartbeats 0
theorem Hist10x8Separated:Hist10x8.Pairwise (NonIsomorphic 12):=
  signatureDistinct 12 Hist10x8 (by decide +kernel)
theorem Hist10x8Weights:∀p,p∈Hist10x8→(orbitList (finiteHost 12) (rel (fromBits 12 p.1))).length=p.2.2:=by
  have h:(Hist10x8.all (weightTest 12))=true:=by decide +kernel
  intro p hit;exact weightSound 12 p (List.all_eq_true.mp h p hit)
#print axioms Hist10x8Separated
#print axioms Hist10x8Weights
end A5.FiniteCheck

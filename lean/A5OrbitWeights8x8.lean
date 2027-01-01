import A5OrbitSize
import A5OrbitDegrees8x8
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 150000
set_option maxHeartbeats 0
theorem Hist8x8Separated:Hist8x8.Pairwise (NonIsomorphic 10):=
  signatureDistinct 10 Hist8x8 (by decide +kernel)
theorem Hist8x8Weights:∀p,p∈Hist8x8→(orbitList (finiteHost 10) (rel (fromBits 10 p.1))).length=p.2.2:=by
  have h:(Hist8x8.all (weightTest 10))=true:=by decide +kernel
  intro p hit;exact weightSound 10 p (List.all_eq_true.mp h p hit)
#print axioms Hist8x8Separated
#print axioms Hist8x8Weights
end A5.FiniteCheck

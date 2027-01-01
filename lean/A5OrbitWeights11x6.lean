import A5OrbitSize
import A5OrbitDegrees11x6
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 150000
set_option maxHeartbeats 0
theorem Hist11x6Separated:Hist11x6.Pairwise (NonIsomorphic 12):=
  signatureDistinct 12 Hist11x6 (by decide +kernel)
theorem Hist11x6Weights:∀p,p∈Hist11x6→(orbitList (finiteHost 12) (rel (fromBits 12 p.1))).length=p.2.2:=by
  have h:(Hist11x6.all (weightTest 12))=true:=by decide +kernel
  intro p hit;exact weightSound 12 p (List.all_eq_true.mp h p hit)
#print axioms Hist11x6Separated
#print axioms Hist11x6Weights
end A5.FiniteCheck

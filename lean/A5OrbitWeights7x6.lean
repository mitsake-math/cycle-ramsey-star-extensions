import A5OrbitSize
import A5OrbitDegrees7x6
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 150000
set_option maxHeartbeats 0
theorem Hist7x6Separated:Hist7x6.Pairwise (NonIsomorphic 10):=
  signatureDistinct 10 Hist7x6 (by decide +kernel)
theorem Hist7x6Weights:∀p,p∈Hist7x6→(orbitList (finiteHost 10) (rel (fromBits 10 p.1))).length=p.2.2:=by
  have h:(Hist7x6.all (weightTest 10))=true:=by decide +kernel
  intro p hit;exact weightSound 10 p (List.all_eq_true.mp h p hit)
#print axioms Hist7x6Separated
#print axioms Hist7x6Weights
end A5.FiniteCheck

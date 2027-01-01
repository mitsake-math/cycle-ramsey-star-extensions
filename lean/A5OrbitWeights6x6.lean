import A5OrbitSize
import A5OrbitDegrees6x6
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 150000
set_option maxHeartbeats 0
theorem Hist6x6Separated:Hist6x6.Pairwise (NonIsomorphic 7):=
  signatureDistinct 7 Hist6x6 (by decide +kernel)
theorem Hist6x6Weights:∀p,p∈Hist6x6→(orbitList (finiteHost 7) (rel (fromBits 7 p.1))).length=p.2.2:=by
  have h:(Hist6x6.all (weightTest 7))=true:=by decide +kernel
  intro p hit;exact weightSound 7 p (List.all_eq_true.mp h p hit)
#print axioms Hist6x6Separated
#print axioms Hist6x6Weights
end A5.FiniteCheck

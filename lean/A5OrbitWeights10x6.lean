import A5OrbitSize
import A5OrbitDegrees10x6
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 150000
set_option maxHeartbeats 0
theorem Hist10x6Separated:Hist10x6.Pairwise (NonIsomorphic 11):=
  signatureDistinct 11 Hist10x6 (by decide +kernel)
theorem Hist10x6Weights:∀p,p∈Hist10x6→(orbitList (finiteHost 11) (rel (fromBits 11 p.1))).length=p.2.2:=by
  have h:(Hist10x6.all (weightTest 11))=true:=by decide +kernel
  intro p hit;exact weightSound 11 p (List.all_eq_true.mp h p hit)
#print axioms Hist10x6Separated
#print axioms Hist10x6Weights
end A5.FiniteCheck

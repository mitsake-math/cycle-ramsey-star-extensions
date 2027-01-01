import A5OrbitSize
import A5OrbitDegrees8x6
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 150000
set_option maxHeartbeats 0
theorem Hist8x6Separated:Hist8x6.Pairwise (NonIsomorphic 9):=
  signatureDistinct 9 Hist8x6 (by decide +kernel)
theorem Hist8x6Weights:∀p,p∈Hist8x6→(orbitList (finiteHost 9) (rel (fromBits 9 p.1))).length=p.2.2:=by
  have h:(Hist8x6.all (weightTest 9))=true:=by decide +kernel
  intro p hit;exact weightSound 9 p (List.all_eq_true.mp h p hit)
#print axioms Hist8x6Separated
#print axioms Hist8x6Weights
end A5.FiniteCheck

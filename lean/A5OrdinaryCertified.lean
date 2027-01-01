import A5Ordinary8Catalogue
import A5Ordinary9Catalogue
import A5EndpointInterpretation
namespace A5.FiniteCheck
open Components
/-- Isomorphisms fix the roles of the colours, permuting the old vertices only. 
A catalogue certifies the isomorphism classes, coverage and each labelled orbit size. -/
theorem ordinaryClassCounts:
    OrdinaryCatalogue 8 6 9 ordinary8List ∧ ordinary8List.length=24 ∧
    (ordinary8List.map (fun p=>p.2.2)).sum=113472 ∧
    OrdinaryCatalogue 9 6 10 ordinary9List ∧ ordinary9List.length=26 ∧
    (ordinary9List.map (fun p=>p.2.2)).sum=247446:=
  ⟨ordinary8x6Complete,rfl,by decide +kernel,ordinary9x6Complete,rfl,by decide +kernel⟩
#print axioms ordinaryClassCounts
end A5.FiniteCheck


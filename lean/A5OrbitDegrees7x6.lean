import A5FiniteGraphLiteral
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 120000
set_option maxHeartbeats 0
-- Source of literal examples: run-7-6.txt; SHA256 5e130d562a48e7b22e6f8588a851200b81af7d50dae9c9d779304a4d886964a6.
def Hist7x6:List (List Nat × Nat × Nat):=[
([],6,1),
([32],6,45)]
theorem Hist7x6Degrees:∀p,p∈Hist7x6→DegreeEvent (rel (fromBits 10 p.1)) 7 3 p.2.1:=by
  have result:(Hist7x6.all (fun p=>run 7 6 10 p.1==some p.2.1))=true:=by decide +kernel
  intro p m;apply checkedRow 7 3 10 p.2.1 p.1 (by decide) (by decide) (by decide);exact beq_iff_eq.mp (List.all_eq_true.mp result p m)
#print axioms Hist7x6Degrees
end A5.FiniteCheck

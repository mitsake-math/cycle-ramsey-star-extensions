import A5FiniteGraphLiteral
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 120000
set_option maxHeartbeats 0
-- Source of literal examples: run-6-6.txt; SHA256 e9f509c75505f3b63f48e8cff8689154e9d8b0b142822d76f0cfa8a4b658df71.
def Hist6x6:List (List Nat × Nat × Nat):=[
([],5,1),
([8],5,21),
([8, 4],4,105),
([0, 4, 16],4,105),
([72, 4],4,630),
([8, 68, 64],4,210),
([8, 4, 0, 0, 64],4,105),
([64, 68],4,420),
([64, 68, 64],4,420),
([64, 64, 64],4,140),
([0, 68, 64],4,35)]
theorem Hist6x6Degrees:∀p,p∈Hist6x6→DegreeEvent (rel (fromBits 7 p.1)) 6 3 p.2.1:=by
  have result:(Hist6x6.all (fun p=>run 6 6 7 p.1==some p.2.1))=true:=by decide +kernel
  intro p m;apply checkedRow 6 3 7 p.2.1 p.1 (by decide) (by decide) (by decide);exact beq_iff_eq.mp (List.all_eq_true.mp result p m)
#print axioms Hist6x6Degrees
end A5.FiniteCheck

import A5FiniteGraphLiteral
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 120000
set_option maxHeartbeats 0
-- Source of literal examples: run-8-6.txt; SHA256 a6856987a0c6b48f45401585bbedce65e4e433a6f27b1e3be6cca8d5b184328a.
def Hist8x6:List (List Nat × Nat × Nat):=[
([],5,1),
([8],5,36),
([8, 4],4,378),
([0, 4, 16],4,252),
([264, 4],4,3780),
([8, 260, 256],4,1260),
([8, 4, 0, 0, 256],4,1260),
([256, 260],4,1512),
([256, 260, 256],4,1512),
([256, 256, 256],4,504),
([0, 260, 256],4,84)]
theorem Hist8x6Degrees:∀p,p∈Hist8x6→DegreeEvent (rel (fromBits 9 p.1)) 8 3 p.2.1:=by
  have result:(Hist8x6.all (fun p=>run 8 6 9 p.1==some p.2.1))=true:=by decide +kernel
  intro p m;apply checkedRow 8 3 9 p.2.1 p.1 (by decide) (by decide) (by decide);exact beq_iff_eq.mp (List.all_eq_true.mp result p m)
#print axioms Hist8x6Degrees
end A5.FiniteCheck

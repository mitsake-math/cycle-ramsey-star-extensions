import A5FiniteGraphLiteral
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 120000
set_option maxHeartbeats 0
-- Source of literal examples: run-11-6.txt; SHA256 24a52c17dd4f353df0ec66add7542ca4fda154fa388a021b2f051455d341286b.
def Hist11x6:List (List Nat × Nat × Nat):=[
([],5,1),
([8],5,66),
([8, 4],4,1485),
([0, 4, 16],4,660),
([2056, 4],4,23760),
([8, 2052, 2048],4,7920),
([8, 4, 0, 0, 2048],4,13860),
([2048, 2052],4,5940),
([2048, 2052, 2048],4,5940),
([2048, 2048, 2048],4,1980),
([0, 2052, 2048],4,220)]
theorem Hist11x6Degrees:∀p,p∈Hist11x6→DegreeEvent (rel (fromBits 12 p.1)) 11 3 p.2.1:=by
  have result:(Hist11x6.all (fun p=>run 11 6 12 p.1==some p.2.1))=true:=by decide +kernel
  intro p m;apply checkedRow 11 3 12 p.2.1 p.1 (by decide) (by decide) (by decide);exact beq_iff_eq.mp (List.all_eq_true.mp result p m)
#print axioms Hist11x6Degrees
end A5.FiniteCheck

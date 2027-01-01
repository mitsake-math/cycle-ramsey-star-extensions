import A5FiniteGraphLiteral
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 120000
set_option maxHeartbeats 0
-- Source of literal examples: run-10-6.txt; SHA256 3f3de1ce55320e54be792e886ceee624e61d6c8dbd908b36d859bac457c53c4e.
def Hist10x6:List (List Nat × Nat × Nat):=[
([],5,1),
([8],5,55),
([8, 4],4,990),
([0, 4, 16],4,495),
([1032, 4],4,13860),
([8, 1028, 1024],4,4620),
([8, 4, 0, 0, 1024],4,6930),
([1024, 1028],4,3960),
([1024, 1028, 1024],4,3960),
([1024, 1024, 1024],4,1320),
([0, 1028, 1024],4,165)]
theorem Hist10x6Degrees:∀p,p∈Hist10x6→DegreeEvent (rel (fromBits 11 p.1)) 10 3 p.2.1:=by
  have result:(Hist10x6.all (fun p=>run 10 6 11 p.1==some p.2.1))=true:=by decide +kernel
  intro p m;apply checkedRow 10 3 11 p.2.1 p.1 (by decide) (by decide) (by decide);exact beq_iff_eq.mp (List.all_eq_true.mp result p m)
#print axioms Hist10x6Degrees
end A5.FiniteCheck

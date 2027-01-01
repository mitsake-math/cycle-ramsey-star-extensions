import A5FiniteGraphLiteral
namespace A5.FiniteCheck
open Components
set_option maxRecDepth 120000
set_option maxHeartbeats 0
-- Source of literal examples: run-9-6.txt; SHA256 04e596c72647f02ae86d19f5a0d51e2039d09558fdd19344c89793b88d1be772.
def Hist9x6:List (List Nat × Nat × Nat):=[
([],6,1),
([8],6,45),
([8, 4],4,630),
([0, 4, 16],4,360),
([520, 4],4,7560),
([8, 516, 512],4,2520),
([8, 4, 0, 0, 512],4,3150),
([512, 516],4,2520),
([512, 516, 512],4,2520),
([512, 512, 512],4,840),
([0, 516, 512],4,120)]
theorem Hist9x6Degrees:∀p,p∈Hist9x6→DegreeEvent (rel (fromBits 10 p.1)) 9 3 p.2.1:=by
  have result:(Hist9x6.all (fun p=>run 9 6 10 p.1==some p.2.1))=true:=by decide +kernel
  intro p m;apply checkedRow 9 3 10 p.2.1 p.1 (by decide) (by decide) (by decide);exact beq_iff_eq.mp (List.all_eq_true.mp result p m)
#print axioms Hist9x6Degrees
end A5.FiniteCheck

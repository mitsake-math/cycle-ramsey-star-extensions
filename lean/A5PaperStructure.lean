import A5ExceptionalStructureIff
namespace A5
variable {V:Type}[DecidableEq V]
/-- The paper S-family has the third chart only on the exceptional (6,6) diagonal. -/
def PaperS(R B:Graph V)(n k:Nat):Prop:=
  Nonempty (Large R B n k) ∨ (n=6 ∧ k=3 ∧ Nonempty (PaperThird R B))
theorem paperStructure(H:Host V){F R B:Graph V}(o:Old F R B){n k:Nat}(hk:3≤k)(hn:2*k≤n)
    (ord:H.all.length=CriticalSize n k):
    Safe F R B n (2*k) ↔
      (n%2=1 ∧ n≤3*k ∧ Nonempty (TShape R B k)) ∨
      ((n%2=0 ∨ 3*k≤n) ∧ (PaperS R B n k ∨ (n=2*k ∧ PaperS B R n k))):=by
  by_cases big:7≤n
  · simpa only [PaperS,show n≠6 by omega,false_and,or_false,not_false_eq_true,and_false] using allTemplateShapes H o hk hn ord big
  · obtain rfl:n=6:=by omega
    obtain rfl:k=3:=by omega
    have size:H.all.length=7:=ord
    simpa [PaperS] using exactSixStructure H size o
#print axioms paperStructure
end A5


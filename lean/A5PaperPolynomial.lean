import A5AllRegularCounts
import A5ExceptionalPolynomial
namespace A5.Components
open A5.Interval.Seven
def allFormula(n k w:Nat):Nat:=if n=6 ∧ k=3 then 34104+w*(93912+w*(86100+w*(28770+w*2100))) else regularZ (CriticalSize n k) n k w
/-- The complete labelled, ordered-colour, wild-edge weighted polynomial of §5.2,
including the exceptional diagonal, on the canonical finite label set. -/
theorem paperPolynomial {n k:Nat}(hk:3≤k)(hn:2*k≤n)(w:Nat):
    let H:=finiteHost (CriticalSize n k)
    ((actualSafe H n (2*k)).map (Components.wt w)).sum=allFormula n k w:=by
  dsimp only
  by_cases ex:n=6 ∧ k=3
  · obtain ⟨rfl,rfl⟩:=ex
    have z:=sixSixWeighted w
    have c:CountsSafe (finiteHost 7) 6 6 w (34104+w*(93912+w*(86100+w*(28770+w*2100)))):=⟨allSafe7,z⟩
    exact countsActual c
  · have sz:(finiteHost (CriticalSize n k)).all.length=CriticalSize n k:=by simp [finiteHost]
    have q:=regularPolynomial (finiteHost (CriticalSize n k)) hk hn ex sz w
    rw [sz] at q;simpa [allFormula,ex] using q
#print axioms paperPolynomial
end A5.Components

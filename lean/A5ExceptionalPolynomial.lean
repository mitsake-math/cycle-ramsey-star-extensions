import A5SevenOrdinary
import A5ExceptionalGraphs
import A5IntervalNumeric
namespace A5.Interval.Seven
/-- The paper's exceptional diagonal: true labelled safe templates on seven labels,
with ordered colours, each counted once with the true wild-edge weight. -/
theorem sixSixWeighted (w:Nat):allSafe7.Nodup ∧
    (∀t,t∈allSafe7 ↔ Safe t.wild t.red t.blue 6 6) ∧
    (allSafe7.map (Components.wt w)).sum=34104+w*(93912+w*(86100+w*(28770+w*2100))):=
  ⟨allSafe7ND,allSafe7Iff, (actualInterval ordinaryMachine w).trans (intervalPolynomial w)⟩
#print axioms sixSixWeighted
end A5.Interval.Seven

import A5SevenOrdinary
import A5ExceptionalGraphs
import A5CountingCheckpoint
namespace A5.Interval.Seven
/-- Reduction of the true exceptional template polynomial to one explicitly supplied,
graph-theoretically certified finite machine, with no hypotheses. -/
theorem exactReduction(w:Nat):
    (allSafe7.map (Components.wt w)).sum=interval step w 21 1 1:=
  actualInterval ordinaryMachine w
#print axioms exactReduction
end A5.Interval.Seven

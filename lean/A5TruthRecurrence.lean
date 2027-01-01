import A5BlockSemantics
namespace A5.Interval
structure TruthLev where
  size:Nat
  get:Nat→Nat
def TruthGood (s:Step)(n:Nat)(L:TruthLev):Prop:=∀i,i<L.size→table s n i=L.get i
def truthCheck(s:Step)(n:Nat)(old new:TruthLev)(i:Nat):Bool:=
  let a:=s (n+1) i false;let b:=s (n+1) i true
  decide (a<old.size ∧ b<old.size ∧ new.get i=stackBits n (old.get a) (old.get b))
theorem truthStep {s:Step}{n:Nat}{L D:TruthLev}(h:TruthGood s n L)(c:∀i,i<D.size→truthCheck s n L D i=true):TruthGood s (n+1) D:=by
  intro i hi;have test:=c i hi
  simp only [truthCheck,decide_eq_true_eq] at test
  rw [table,h _ test.1,h _ test.2.1,test.2.2]
#print axioms truthStep
end A5.Interval

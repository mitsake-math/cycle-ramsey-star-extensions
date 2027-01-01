import A5FiniteGraphDegree
namespace A5.FiniteCheck
open Components
def fromBits (n:Nat)(rows:List Nat):BGraph (Fin n):=fun x y=>(x != y) && ((rows[min x.val y.val]?).getD 0).testBit (max x.val y.val)
theorem literalSimple(n:Nat)(rows:List Nat):Simple (rel (fromBits n rows)):=by
  constructor
  · intro x;simp [rel,fromBits]
  · intro x y;simp only [rel,fromBits,Bool.and_eq_true,bne_iff_ne]
    rw [Nat.min_comm y.val x.val,Nat.max_comm y.val x.val];exact fun ⟨ne,e⟩=>⟨ne.symm,e⟩
def run(n s N:Nat)(rows:List Nat):Option Nat:=score (finiteHost N) (fromBits N rows) n (s/2)
theorem checkedRow(n k N d:Nat)(rows:List Nat)(hk:3≤k)(hn:2*k≤n)(ord:N=CriticalSize n k)
    (v:run n (2*k) N rows=some d):DegreeEvent (rel (fromBits N rows)) n k d:=by
  have eq:2*k/2=k:=by omega
  unfold run at v;rw [eq] at v
  apply (scoreCorrect (finiteHost N) (fromBits N rows) (literalSimple ..) hk hn ?_ _).mp v
  simpa [finiteHost] using ord
#print axioms checkedRow
end A5.FiniteCheck

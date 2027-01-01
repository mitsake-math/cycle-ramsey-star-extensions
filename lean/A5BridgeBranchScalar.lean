import A5BridgeBranchFibers
namespace A5.BridgeTree
open Components TCount
/-- Count of a labelled family of connected branches, each marked by one
of its own vertices and one of the a available root-block vertices. -/
def branchesP (a:Nat):(t:Nat)→Nat
  | 0=>1
  | j+1=>((List.range (j+1)).map (fun i=>binom j i*(ordinaryC (i+1)*(((i+1)*a)*branchesP a (j-i))))).sum
termination_by t=>t
decreasing_by omega
theorem markedCount {V:Type}[DecidableEq V](K:List V)(nk:K.Nodup)(Y:List V)(nd:Y.Nodup):
    Counted (Marked K Y) (branchesP K.length Y.length):=by
  generalize yn:Y.length=n
  induction n using Nat.strongRecOn generalizing Y with
  | ind n ih=>
    cases Y with
    | nil=>simp at yn;subst n;rw [branchesP];exact zeroMarks K
    | cons t l=>
      subst n
      let f(i z:Nat):=ordinaryC i*((i*K.length)*branchesP K.length z)
      let w(X:List V):=f X.length (rest (t::l) X).length
      have q:=countedPartition (keysOf t l) (keysND nd) (Marked K (t::l))
        (fun m=>reach m.1 t (t::l)) w (fun m _=>reachKey m.1 t l) (by
          intro X xm;let A:Key t l:=⟨X,xm⟩
          have sz:=complementSize nd (valid A)
          have lt:(rest (t::l) A.val).length<(t::l).length:=by rw [sz];simp;omega
          exact partCount nd nk A (ih _ lt _ (outsideND A nd) rfl))
      have s:=bins nd f;change ((keysOf t l).map w).sum=_ at s
      rw [s] at q;change Counted _ (branchesP K.length (l.length+1));rw [branchesP];exact q
#print axioms markedCount
end A5.BridgeTree

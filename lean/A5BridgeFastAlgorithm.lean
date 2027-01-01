import A5BridgeTreeScalar
namespace A5.BridgeTree
open Components TCount
/-- Executable fast recurrence for positive orders. Its unused order-zero
sentinel is zero, not a convention about the graph on no vertices. -/
def fastB:(n:Nat)→Nat
  | 0=>0
  | j+1=>ordinaryC (j+1)-((List.range j).attach.map (fun i=>binom j i.val*(fastB (i.val+1)*branchesP (i.val+1) (j-i.val)))).sum
termination_by n=>n
decreasing_by have h:=List.mem_range.mp i.property;omega
theorem fastBCorrect (j:Nat):fastB (j+1)=ordinaryB (j+1):=by
  induction j using Nat.strongRecOn with
  | ind j ih=>
    rw [fastB,bridgeTreeRecurrence]
    apply congrArg (fun n=>ordinaryC (j+1)-n);apply congrArg List.sum
    have q:((List.range j).attach.map (fun i=>binom j i.val*(fastB (i.val+1)*branchesP (i.val+1) (j-i.val))))=
      ((List.range j).attach.map (fun i=>binom j i.val*(ordinaryB (i.val+1)*branchesP (i.val+1) (j-i.val)))):=by
      apply List.map_inj_left.mpr;intro i _;rw [ih _ (List.mem_range.mp i.property)]
    rw [q];simp
theorem bridgeAlgorithmsAgree (j:Nat):fastB (j+1)=bFinite (j+1):=(fastBCorrect j).trans (bFiniteCorrect _)
#print axioms fastBCorrect
#print axioms bridgeAlgorithmsAgree
end A5.BridgeTree

import A5ActiveRankBound
import A5TableActualTotals
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
theorem feasibleSupport(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n<3*k)){G:Graph V}(sg:Simple G)(ok:Feasible G n k):
    (supportKey H.all G).length≤2*k ∧ ((supportKey H.all G).length=2*k→graphRank G H.all=k ∧ MatchingEdges G):=by
  have rk:graphRank G H.all≤k:=by rcases (rankFeasibility H sg hk hn ord range).mp ok with h|⟨h,_⟩ <;> omega
  obtain ⟨bound,matchEq⟩:=actualSupportRank H.nd sg (fun x y _=>⟨H.full x,H.full y⟩)
  exact ⟨by omega,fun eq=>⟨by omega,matchEq (by omega)⟩⟩
theorem nonmatchingCount(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n<3*k)):
    countS (allGraphs H.all H.nd) (fun G=>Feasible G n k ∧ ¬MatchingEdges G)≤topNumber H.all.length (2*k-1):=by
  classical
  let A:=(allGraphs H.all H.nd).filter (fun G=>@decide (Feasible G n k ∧ ¬MatchingEdges G) (Classical.propDecidable _))
  let B:=atMostSupport H.all (2*k-1)
  have sub:A⊆B:=by
    intro G m;obtain ⟨g,h⟩:=List.mem_filter.mp m
    have z:Feasible G n k ∧ ¬MatchingEdges G:=@of_decide_eq_true _ (Classical.propDecidable _) h
    have s:=feasibleSupport H hk hn ord range ((allGraphsIff H.nd G).mp g).1 z.1
    have ne:(supportKey H.all G).length≠2*k:=fun eq=>z.2 (s.2 eq).2
    exact (supportLimitIff H.nd _ _).mpr ⟨g,by omega⟩
  have d:A.Nodup:=(allGraphsSize H.nd).1.filter _
  exact Nat.le_trans (size_le d sub) (Nat.le_of_eq (supportLimitCount H.nd (2*k-1)).2)
theorem binomPower(N i:Nat):binom N i≤N^i:=by
  induction N generalizing i with
  | zero=>cases i <;> simp [binom]
  | succ n ih=>
    cases i with
    | zero=>simp [binom]
    | succ i=>
      rw [binom];apply Nat.le_trans (Nat.add_le_add (ih i) (ih (i+1)))
      have m:n^i≤(n+1)^i:=Nat.pow_le_pow_left (by omega) i
      calc n^i+n^(i+1)=n^i*(n+1):=by simp [Nat.pow_succ,Nat.mul_add,Nat.add_comm]
           _≤(n+1)^i*(n+1):=Nat.mul_le_mul_right _ m
           _=(n+1)^(i+1):=by rw [Nat.pow_succ]
theorem supportPower(N m:Nat)(pos:1≤N):topNumber N m≤((m+1)*2^pairsN m)*N^m:=by
  have bound(i:Nat)(le:i≤m):binom N i*ordinaryQ i≤N^m*2^pairsN m:=by
    have q:ordinaryQ i≤2^pairsN i:=by rw [qStep];exact Nat.sub_le _ _
    exact Nat.mul_le_mul (Nat.le_trans (binomPower N i) (Nat.pow_le_pow_right pos le))
      (Nat.le_trans q (Nat.pow_le_pow_right (by decide) (pairsMonotone le)))
  have sumLE{A:Type}(l:List A)(f:A→Nat)(c:Nat)(h:∀x∈l,f x≤c):(l.map f).sum≤l.length*c:=by
    induction l with|nil=>simp|cons a l ih=>simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul];rw [Nat.add_comm];exact Nat.add_le_add (ih (fun x m=>h x (List.mem_cons_of_mem _ m))) (h a List.mem_cons_self)
  have z:=sumLE (List.range (m+1)) (fun i=>binom N i*ordinaryQ i) _ (fun i mi=>bound i (by have h:=List.mem_range.mp mi;omega))
  simpa [topNumber,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using z
theorem nonmatchingPower(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n<3*k)):countS (allGraphs H.all H.nd) (fun G=>Feasible G n k ∧ ¬MatchingEdges G)
      ≤((2*k-1+1)*2^pairsN (2*k-1))*H.all.length^(2*k-1):=by
  have pos:1≤H.all.length:=by unfold CriticalSize at ord;split at ord <;> omega
  exact Nat.le_trans (nonmatchingCount H hk hn ord range) (supportPower _ _ pos)
theorem allOtherShapes(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n<3*k)):countS (allGraphs H.all H.nd) (fun G=>Feasible G n k ∧ ¬((supportKey H.all G).length=2*k ∧ MatchingEdges G))
      ≤((2*k-1+1)*2^pairsN (2*k-1))*H.all.length^(2*k-1):=by
  classical
  let A:=(allGraphs H.all H.nd).filter (fun G=>@decide (Feasible G n k ∧ ¬((supportKey H.all G).length=2*k ∧ MatchingEdges G)) (Classical.propDecidable _))
  let B:=atMostSupport H.all (2*k-1)
  have sub:A⊆B:=by
    intro G m;obtain ⟨g,h⟩:=List.mem_filter.mp m
    have z:Feasible G n k ∧ ¬((supportKey H.all G).length=2*k ∧ MatchingEdges G):=@of_decide_eq_true _ (Classical.propDecidable _) h
    have s:=feasibleSupport H hk hn ord range ((allGraphsIff H.nd G).mp g).1 z.1
    have ne:(supportKey H.all G).length≠2*k:=fun eq=>z.2 ⟨eq,(s.2 eq).2⟩
    exact (supportLimitIff H.nd _ _).mpr ⟨g,by omega⟩
  have d:A.Nodup:=(allGraphsSize H.nd).1.filter _
  have pos:1≤H.all.length:=by unfold CriticalSize at ord;split at ord <;> omega
  exact Nat.le_trans (size_le d sub) (Nat.le_trans (Nat.le_of_eq (supportLimitCount H.nd (2*k-1)).2) (supportPower _ _ pos))
#print axioms allOtherShapes
#print axioms feasibleSupport
#print axioms nonmatchingPower
end A5.Components

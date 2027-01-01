import A5BridgeComponents
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
noncomputable def bRankTerm{u:List V}(r:Nat)(t:Tmpl u):Nat:=if graphRank t.red u=r then bWt t else 0
noncomputable def bRankMass(u:List V)(nd:u.Nodup)(r:Nat):Nat:=((allT u nd).map (bRankTerm r)).sum
noncomputable def bRankGraphs(u:List V)(nd:u.Nodup)(r:Nat):List (Graph V):=by classical exact (allGraphs u nd).filter (fun G=>decide (graphRank G u=r ∧ ¬HasBridge G))
theorem bRankGraphsIff {u:List V}(nd:u.Nodup)(r:Nat)(G:Graph V):
    G∈bRankGraphs u nd r ↔ Simple G ∧ Supported G u ∧ graphRank G u=r ∧ ¬HasBridge G:=by
  classical simp [bRankGraphs,allGraphsIff,and_assoc]
theorem bRankGraphsND {u:List V}(nd:u.Nodup)(r:Nat):(bRankGraphs u nd r).Nodup:=by classical exact (allGraphsSize nd).1.filter _
theorem bRankMassIsCard {u:List V}(nd:u.Nodup)(r:Nat):(bRankGraphs u nd r).length=bRankMass u nd r:=by
  classical
  have gen(L:List (Tmpl u)):((toPlainGraphs L).filter (fun G=>decide (graphRank G u=r ∧ ¬HasBridge G))).length=(L.map (bRankTerm r)).sum:=by
    induction L with
    | nil=>rfl
    | cons t l ih=>
      by_cases p:IsPlain t <;> by_cases k:graphRank t.red u=r <;> by_cases j:HasBridge t.red <;> simp [bWt,j,toPlainGraphs,pureList,bRankTerm,p,k,plainWt,Nat.add_comm] at ih ⊢ <;> omega
  exact gen _
theorem bRankCell {a:V}{l:List V}(nd:(a::l).Nodup)(X:Key a l)(r:Nat):
    ((cell nd X).map (bRankTerm r)).sum=
      bConnected a X.val (insideND X nd) *
      (if X.val.length-1≤r then bRankMass (rest (a::l) X.val) (outsideND X nd) (r-(X.val.length-1)) else 0):=by
  classical
  let i:=X.val.length-1;let Y:=rest (a::l) X.val;let A:=allT Y (outsideND X nd);let C:=connL a X.val (insideND X nd)
  let factor:=if i≤r then bRankMass Y (outsideND X nd) (r-i) else 0
  have vs:=valid X;have sz:=complementSize nd vs;have ox:=(anchoredSize vs).2.2.length_le
  have split:(a::l).length=X.val.length+Y.length:=by
    have non:=List.length_pos_of_mem (anchoredSize vs).2.1;simp only [List.length_cons] at ox ⊢;dsimp [Y];omega
  have inner(L:Tmpl X.val)(m:L∈C):((A.map (join (incl X) L)).map (bRankTerm r)).sum=bWt L*factor:=by
    have root:∀x,x∈X.val→Walk L.red a x:=memConn.mp m
    have val(R:Tmpl Y):bRankTerm r (join (incl X) L R)=bWt L*(if i≤r then bRankTerm (r-i) R else 0):=by
      have rk:graphRank (join (incl X) L R).red (a::l)=i+graphRank R.red Y:=rankJoin (incl X) L R (anchoredSize vs).2.1 root split
      have wp:=bJoin (incl X) (anchoredCanonical nd vs) L R
      by_cases le:i≤r
      · by_cases rr:graphRank R.red Y=r-i
        · have yes:i+graphRank R.red Y=r:=by omega
          rw [bRankTerm,if_pos (rk.trans yes),wp,if_pos le,bRankTerm,if_pos rr]
        · have no:i+graphRank R.red Y≠r:=by omega
          simp only [bRankTerm,rk,no,rr,if_pos le,if_false,Nat.mul_zero]
      · have no:i+graphRank R.red Y≠r:=by omega
        simp only [bRankTerm,rk,no,if_neg le,if_false,Nat.mul_zero]
    rw [List.map_map];change (A.map (fun R=>bRankTerm r (join (incl X) L R))).sum=_
    simp only [val,cartMul]
    by_cases le:i≤r
    · simp [le,factor,bRankMass,A]
    · simp [le,factor,cartConst]
  unfold cell;rw [cartFlat]
  have mapEq:(C.map (fun L=>((A.map (join (incl X) L)).map (bRankTerm r)).sum))=C.map (fun L=>bWt L*factor):=List.map_inj_left.mpr inner
  change (C.map _).sum=_
  rw [mapEq];simpa only [Nat.mul_comm] using cartMul C bWt factor
#print axioms bRankMassIsCard
#print axioms bRankCell
end A5.Components

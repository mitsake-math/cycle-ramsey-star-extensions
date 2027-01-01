import A5BridgeRankCells
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
/-- Count all bridgeless labelled simple graphs on n vertices with actual graph rank r. -/
noncomputable def bRankG (n r:Nat):Nat:=match n with
  | 0=>if r=0 then 1 else 0
  | j+1=>((List.range (j+1)).attach.map (fun i=>if i.val≤r then binom j i.val*ordinaryB (i.val+1)*bRankG (j-i.val) (r-i.val) else 0)).sum
termination_by n
decreasing_by omega
theorem bRankGStep(j r:Nat):bRankG (j+1) r=((List.range (j+1)).map (fun i=>if i≤r then binom j i*ordinaryB (i+1)*bRankG (j-i) (r-i) else 0)).sum:=by rw [bRankG];simp
private theorem permS {A:Type}{x y:List A}(p:x.Perm y)(f:A→Nat):(x.map f).sum=(y.map f).sum:=by
  induction p with|nil=>rfl|cons a _ ih=>simp [ih]|swap a b l=>simp [Nat.add_left_comm]|trans _ _ h j=>exact h.trans j
theorem bridgeGraphRankMass(n:Nat):∀u:List V,u.length=n→∀(nd:u.Nodup)(r:Nat),bRankMass u nd r=bRankG n r:=by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro u le nd r;cases u with
    | nil=>
      cases le;have z(t:Tmpl ([]:List V)):graphRank t.red []=0:=by simp [graphRank]
      have no(t:Tmpl ([]:List V)):¬HasBridge t.red:=by rintro ⟨a,b,e,_,_,_⟩;exact List.not_mem_nil ((t.lr a b e).1)
      by_cases e:r=0
      · subst r;have e:(bRankTerm (u:=[]) (V:=V) 0)=wt 0:=funext (fun t=>by simp [bRankTerm,z,bWt,no]);unfold bRankMass;rw [e,allWeight];simp [bRankG,pairsN]
      · have nzero:0≠r:=Ne.symm e;have q:(bRankTerm (u:=[]) (V:=V) r)=(fun _=>0):=funext (fun t=>by simp [bRankTerm,z,nzero]);simp [bRankMass,q,cartConst,bRankG,e]
    | cons a l=>
      cases le
      let F(i:Nat):=ordinaryB (i+1)*(if i≤r then bRankG (l.length-i) (r-i) else 0)
      have h:bRankMass (a::l) nd r=(((keysOf a l).attach).map (fun X=>((cell nd X).map (bRankTerm r)).sum)).sum:=by
        unfold bRankMass;have p:=permS (decomposition nd).symm (bRankTerm r);rw [cartFlat] at p;exact p
      have per(X:Key a l):((cell nd X).map (bRankTerm r)).sum=F (X.val.length-1):=by
        rw [bRankCell];have vx:=valid X;have c:=complementSize nd vx;have nn:=(anchoredSize vx).1
        have weight:bConnected a X.val (insideND X nd)=ordinaryB (X.val.length-1+1):=by
          rw [bConnectedValue _ (anchoredSize vx).2.1];exact congrArg ordinaryB nn
        rw [weight];unfold F
        by_cases hy:X.val.length-1≤r
        · rw [if_pos hy,if_pos hy,ih (l.length-(X.val.length-1)) (by simp;omega) _ c]
        · rw [if_neg hy,if_neg hy]
      have p1:((keysOf a l).attach.map (fun X=>((cell nd X).map (bRankTerm r)).sum))=(keysOf a l).attach.map (fun X=>F (X.val.length-1)):=List.map_inj_left.mpr (fun X _=>per X)
      have p2:((keysOf a l).attach.map (fun X=>F (X.val.length-1)))=(keysOf a l).map (fun X=>F (X.length-1)):=by simp
      rw [p1,p2,keysOf,cartFlat] at h
      have each(i:Nat):((anchored a l i).map (fun X=>F (X.length-1))).sum=(if i≤r then binom l.length i*ordinaryB (i+1)*bRankG (l.length-i) (r-i) else 0):=by
        have q:((anchored a l i).map (fun X=>F (X.length-1)))=(anchored a l i).map (fun _=>F i):=by
          apply List.map_inj_left.mpr;intro X mx;rw [(anchoredSize mx).1];simp
        rw [q,cartConst];by_cases e:i≤r <;> simp [anchored,subsCount,F,e,Nat.mul_assoc]
      rw [List.length_cons,bRankGStep];simpa only [each] using h
theorem bridgelessRankCount {u:List V}(nd:u.Nodup)(r:Nat):(bRankGraphs u nd r).length=bRankG u.length r:=(bRankMassIsCard nd r).trans (bridgeGraphRankMass _ _ rfl nd r)
#print axioms bridgelessRankCount
end A5.Components

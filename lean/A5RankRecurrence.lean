import A5RankCells
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
/-- Count all labelled simple graphs on n vertices with actual graph rank r. -/
def rankG (n r:Nat):Nat:=match n with
  | 0=>if r=0 then 1 else 0
  | j+1=>((List.range (j+1)).attach.map (fun i=>if i.val≤r then binom j i.val*ordinaryC (i.val+1)*rankG (j-i.val) (r-i.val) else 0)).sum
termination_by n
decreasing_by omega
theorem rankGStep(j r:Nat):rankG (j+1) r=((List.range (j+1)).map (fun i=>if i≤r then binom j i*ordinaryC (i+1)*rankG (j-i) (r-i) else 0)).sum:=by rw [rankG];simp
private theorem permS {A:Type}{x y:List A}(p:x.Perm y)(f:A→Nat):(x.map f).sum=(y.map f).sum:=by
  induction p with|nil=>rfl|cons a _ ih=>simp [ih]|swap a b l=>simp [Nat.add_left_comm]|trans _ _ h j=>exact h.trans j
theorem graphRankMass(n:Nat):∀u:List V,u.length=n→∀(nd:u.Nodup)(r:Nat),rankMass u nd r=rankG n r:=by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro u le nd r;cases u with
    | nil=>
      cases le;have z(t:Tmpl ([]:List V)):graphRank t.red []=0:=by simp [graphRank]
      by_cases e:r=0
      · subst r;have e:(rankTerm (u:=[]) (V:=V) 0)=wt 0:=funext (fun t=>by simp [rankTerm,z]);unfold rankMass;rw [e,allWeight];simp [rankG,pairsN]
      · have nzero:0≠r:=Ne.symm e;have q:(rankTerm (u:=[]) (V:=V) r)=(fun _=>0):=funext (fun t=>by simp [rankTerm,z,nzero]);simp [rankMass,q,cartConst,rankG,e]
    | cons a l=>
      cases le
      let F(i:Nat):=ordinaryC (i+1)*(if i≤r then rankG (l.length-i) (r-i) else 0)
      have h:rankMass (a::l) nd r=(((keysOf a l).attach).map (fun X=>((cell nd X).map (rankTerm r)).sum)).sum:=by
        unfold rankMass;have p:=permS (decomposition nd).symm (rankTerm r);rw [cartFlat] at p;exact p
      have per(X:Key a l):((cell nd X).map (rankTerm r)).sum=F (X.val.length-1):=by
        rw [rankCell];have vx:=valid X;have c:=complementSize nd vx;have nn:=(anchoredSize vx).1
        have weight:connectedWeight a X.val (insideND X nd) 0=ordinaryC (X.val.length-1+1):=by
          obtain ⟨t,mt,eq⟩:=List.mem_map.mp vx
          have f:=scalarCorrect 0 (X.val.length-1) a t (subsSound mt).2
          have nd':(a::t).Nodup:=eq.symm ▸ (insideND X nd)
          rw [←rawOk a (insideND X nd)];exact (congrArg (fun Z=>raw a Z 0) eq.symm).trans ((rawOk a nd' 0).trans (f nd'))
        rw [weight];unfold F
        by_cases hy:X.val.length-1≤r
        · rw [if_pos hy,if_pos hy,ih (l.length-(X.val.length-1)) (by simp;omega) _ c]
        · rw [if_neg hy,if_neg hy]
      have p1:((keysOf a l).attach.map (fun X=>((cell nd X).map (rankTerm r)).sum))=(keysOf a l).attach.map (fun X=>F (X.val.length-1)):=List.map_inj_left.mpr (fun X _=>per X)
      have p2:((keysOf a l).attach.map (fun X=>F (X.val.length-1)))=(keysOf a l).map (fun X=>F (X.length-1)):=by simp
      rw [p1,p2,keysOf,cartFlat] at h
      have each(i:Nat):((anchored a l i).map (fun X=>F (X.length-1))).sum=(if i≤r then binom l.length i*ordinaryC (i+1)*rankG (l.length-i) (r-i) else 0):=by
        have q:((anchored a l i).map (fun X=>F (X.length-1)))=(anchored a l i).map (fun _=>F i):=by
          apply List.map_inj_left.mpr;intro X mx;rw [(anchoredSize mx).1];simp
        rw [q,cartConst];by_cases e:i≤r <;> simp [anchored,subsCount,F,e,Nat.mul_assoc]
      rw [List.length_cons,rankGStep];simpa only [each] using h
theorem ordinaryRankCount {u:List V}(nd:u.Nodup)(r:Nat):(rankGraphs u nd r).length=rankG u.length r:=(rankMassIsCard nd r).trans (graphRankMass _ _ rfl nd r)
#print axioms ordinaryRankCount
end A5.Components

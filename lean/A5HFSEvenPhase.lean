import A5HFSWordAutomaton
namespace A5.HFS
variable {V:Type} [DecidableEq V]
structure Phase {G:Graph V}{U:List V}{n:Nat}(f:RimFrame G U n) where
  side:V→Bool
  flip:∀x,x∈f.c.s → side (f.c.next x)=(!side x)
  sideA:∀x,x∈f.c.s → G f.a x → side x=false
  sideB:∀x,x∈f.c.s → G f.b x → side x=true
omit [DecidableEq V] in
private theorem flatN (l:List V):sumOn l (fun _=>2)=l.length*2:=by
  induction l with|nil=>rfl|cons a l ih=>change 2+sumOn l _=(l.length+1)*2;rw [ih];omega
theorem directedPhase {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(even:n%2=0)
    (f:RimFrame G U n)(ban:¬Nonempty (Cycle G (n-1)))(mid:exteriorSum f=n-2)
    {t:V}(mt:t∈f.c.s)(at0:G f.a t)(bt1:G f.b (f.c.next t)):Nonempty (Phase f):=by
  classical
  let c:=f.c;let L:=n-2;let v:=iterateStep c.next t
  let w(x:V):=Align.mark (flagEdge G f.a x) (flagEdge G f.b x)
  let xs(i:Nat):=w (v i)
  let M:=marks G f.a f.b
  let e(x:V):=Align.cost (w (c.next x)) (w (c.next (c.next x)))
  have m(i:Nat):v i∈c.s:=traceInside c mt i
  obtain ⟨ret,nd,all⟩:=cycleTrace c mt
  obtain ⟨aa,bb,ab,ba,_⟩:=outsideRules sg big f ban
  have A(x:V):Align.a (w x)=flagEdge G f.a x:=(Align.decodes ..).1
  have B(x:V):Align.b (w x)=flagEdge G f.b x:=(Align.decodes ..).2
  have pop(x:V):Align.pop (w x)=M x:=by unfold Align.pop;rw [A,B];rfl
  have ant(t:V)(mt:t∈c.s):
      ((flagEdge G f.a t && flagEdge G f.a (c.next t))=false) ∧ ((flagEdge G f.b t && flagEdge G f.b (c.next t))=false):=by
    have i:=aa t mt;have j:=bb t mt;simp [flagEdge,c];exact ⟨i,j⟩
  have l(t:V)(mt:t∈c.s):Align.ok (w t) (w (c.next t)) (w (c.next (c.next t)))=true:=by
    have u:=ant t mt;have v:=ant _ (c.inside _ mt);have i:=ab t mt;have j:=ba t mt
    have k:=aa (c.next t) (c.inside _ mt);have o:=bb (c.next t) (c.inside _ mt)
    have a0:=aa t mt;have b0:=bb t mt
    simp only [Align.ok,legal3,dual,A,B,flagEdge,Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_false_imp] <;> simp_all [c,flagEdge]
  have csum(x:V)(mx:x∈c.s):e x + M (c.next x)+M (c.next (c.next x))=2:=by
    have u:=ant _ (c.inside _ mx)
    have z:=Align.costDouble (w (c.next x)) (w (c.next (c.next x))) (by rw [A,A];exact u.1) (by rw [B,B];exact u.2)
    simpa only [pop] using z
  have total:=sumCong c.s csum
  have twice:sumOn c.s (fun x=>M (c.next (c.next x)))=sumOn c.s M:=(cycSumNext c (fun x=>M (c.next x))).trans (cycSumNext c M)
  simp only [sumAdd,cycSumNext c M,twice,flatN,c.len] at total
  have marksEq:sumOn c.s M=degOn G f.a f.c.s+degOn G f.b f.c.s:=marksSum .. 
  have ⟨da,db⟩:=rimDegree sg f;change degOn G f.a U+degOn G f.b U=n-2 at mid
  have maxCost:sumOn c.s e≤4:=by omega
  have pc:c.s.Perm ((List.range L).map v):=permSameLength c.nd (fun x m=>(all x).mp m) (by simp [c.len,L])
  have pSum:=sumPerm pc e
  have cost:partialSum (fun i=>Align.cost (xs (i+1)) (xs (i+2))) L≤4:=by
    have eq:partialSum (fun i=>Align.cost (xs (i+1)) (xs (i+2))) L=sumOn c.s e:=by
      simpa only [sumOn,partialSum,List.map_map,Function.comp_def] using pSum.symm
    omega
  have start:xs 0=1:=by
    have b0:¬G f.b t:=fun z=>bb t mt z bt1
    simp [xs,v,iterateStep,w,flagEdge,at0,b0,Align.mark,code,bit]
  have n1:xs 1=2:=by
    have a1:=aa t mt at0
    simp [xs,v,c,iterateStep,w,flagEdge,bt1,a1,Align.mark,code,bit]
  have cy:xs L=1:=(congrArg w ret).trans start
  have c1:xs (L+1)=2:=(congrArg (fun q=>w (c.next q)) ret).trans n1
  have aligned:=Align.integrate xs start n1 cy c1 (by dsimp [L];omega) (fun i _=>l _ (m i)) cost
  let col(x:V):Bool:=decide (∃i,i<L ∧ v i=x ∧ i%2=1)
  have get(i:Nat)(lt:i<L):col (v i)=decide (i%2=1):=by
    have eq:(∃j,j<L ∧ v j=v i ∧ j%2=1) ↔ i%2=1:=by
      constructor
      · rintro ⟨j,lj,h,p⟩;have ji:=injectionRange nd lj lt h;exact ji ▸ p
      · exact fun p=>⟨i,lt,rfl,p⟩
    simp [col,eq]
  have valnext(i:Nat)(lt:i<L):col (v (i+1))=(!col (v i)):=by
    rw [get i lt]
    by_cases last:i+1=L
    · have wr:v (i+1)=v 0:=last ▸ ret
      rw [wr,get 0 (by dsimp [L];omega)]
      have e:i%2=1:=by dsimp [L] at last;omega
      simp [e]
    · rw [get (i+1) (by omega)];by_cases e:i%2=1 <;> simp [e] <;> omega
  refine ⟨⟨col,?_,?_,?_⟩⟩
  · intro x mx;obtain ⟨i,lt,h⟩:=List.mem_map.mp ((all x).mp mx);exact h ▸ valnext i (List.mem_range.mp lt)
  · intro x mx ax;obtain ⟨i,lt,h⟩:=List.mem_map.mp ((all x).mp mx);change v i=x at h;subst x
    have li:=List.mem_range.mp lt;rw [get i li];by_cases odd:i%2=1
    · have al:=aligned i li;simp [Align.wrong,odd,xs,A,flagEdge,ax] at al
    · simp [odd]
  · intro x mx bx;obtain ⟨i,lt,h⟩:=List.mem_map.mp ((all x).mp mx);change v i=x at h;subst x
    have li:=List.mem_range.mp lt;rw [get i li];by_cases odd:i%2=1
    · simp [odd]
    · have al:=aligned i li;simp [Align.wrong,odd,xs,B,flagEdge,bx] at al
#print axioms directedPhase
end A5.HFS

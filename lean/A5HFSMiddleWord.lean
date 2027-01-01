import A5HFSRimCaps
namespace A5.HFS
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem aHole {G:Graph V}{L:Nat}(c:Cycle G L){x:V}(pos:0<holes c x):∃t,t∈c.s ∧ isHole c x t:=by
  classical
  apply Classical.byContradiction;intro none
  let e(t:V):Nat:=if flagEdge G x t || flagEdge G x (c.next t) then 0 else 1
  have bound:=sumConstantLe c.s e 0 (by
    intro t m
    have z:¬isHole c x t:=fun h=>none ⟨t,m,h⟩
    by_cases a:G x t <;> by_cases b:G x (c.next t) <;> simp_all [e,isHole,flagEdge])
  change 0<sumOn c.s e at pos;omega

theorem threeTerms (l:List V)(p:V→Nat){x y z:V}(mx:x∈l)(my:y∈l)(mz:z∈l)
    (xy:x≠y)(xz:x≠z)(yz:y≠z):p x+p y+p z≤sumOn l p:=by
  have perm:=List.perm_cons_erase mx;have eq:=sumPerm perm p
  change sumOn l p=p x+sumOn (l.erase x) p at eq
  have b:=twoTerms (l.erase x) p ((List.mem_erase_of_ne (Ne.symm xy)).mpr my) ((List.mem_erase_of_ne (Ne.symm xz)).mpr mz) yz;omega

private theorem oddIndex (i:Nat)(p:i≠0)(q:i≠1)(even:¬(2≤i ∧ i%2=0)):3≤i ∧ i%2=1:=by
  by_cases h:i=2
  · subst i;exact False.elim (even (by decide))
  · omega
theorem middleWord {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(odd:n%2=1)
    (f:RimFrame G U n)(ban:¬Nonempty (Cycle G (n-1)))
    (middle:exteriorSum f=n-2)(ord:degOn G f.b U≤degOn G f.a U):
    ∃t,t∈f.c.s ∧ ∀i,i<n-2 →
     (G f.a (iterateStep f.c.next t i) ↔ 2≤i ∧ i%2=0) ∧
     (G f.b (iterateStep f.c.next t i) ↔ 3≤i ∧ i%2=1):=by
  classical
  let c:=f.c;let a:=f.a;let b:=f.b;let L:=n-2
  have no:¬Nonempty (Cycle G ((n-2)+1)):=by rwa [show n-2+1=n-1 by omega]
  obtain ⟨da,db⟩:=rimDegree sg f
  change degOn G f.a U=1+degOn G f.a c.s at da
  change degOn G f.b U=1+degOn G f.b c.s at db
  change degOn G f.a U+degOn G f.b U=n-2 at middle
  have h1:=holeIdentity sg c (by omega) no f.oa;have h2:=holeIdentity sg c (by omega) no f.ob
  have za:holes c a=1:=by change holes c f.a=1;omega
  have dis(t:V)(mt:t∈c.s)(ax:G a t):¬G b t:=noSharedOne sg big f ban (by change holes c a≤1;omega) mt ax
  obtain ⟨t,mt,hole⟩:=aHole c (by rw [za];decide)
  let v:=iterateStep c.next t
  have m(i:Nat):v i∈c.s:=traceInside c mt i
  obtain ⟨ret,nd,_⟩:=cycleTrace c mt
  have inj(i j:Nat)(hi:i<L)(hj:j<L)(eq:v i=v j):i=j:=injectionRange nd hi hj eq
  obtain ⟨antic,_,cross,back,_⟩:=outsideRules sg big f ban
  have alt(i:Nat)(lo:0<i)(hi:i<L):G a (v (i+1)) ↔ ¬G a (v i):=by
    constructor
    · intro p q;exact antic _ (m i) q p
    · intro q;apply Classical.byContradiction;intro p
      have hh:=twoHoles c mt (m i) (fun e=>by have :=inj 0 i (by dsimp [L];omega) hi e;omega) hole (show isHole c a (v i) from ⟨q,p⟩);omega
  have Avec(i:Nat)(hi:i<L):G a (v i) ↔ 2≤i ∧ i%2=0:=by
    induction i with
    | zero=>simp [v,iterateStep,hole.1]
    | succ i ih=>
      by_cases z:i=0
      · subst i;simpa [v,iterateStep] using (show G a (c.next t) ↔ False from iff_false_intro hole.2)
      · rw [alt i (by omega) (by omega),ih (by omega)];omega
  have ag2:G a (v 2):=(Avec 2 (by dsimp [L];omega)).mpr (by decide)
  have agLast:G a (v (L-1)):=(Avec (L-1) (by dsimp [L];omega)).mpr (by dsimp [L];omega)
  have z0:¬G b (v 0):=fun h=>back t mt h ag2
  have z1:¬G b (v 1):=by
    have old:=cross _ (m (L-1)) agLast;change ¬G b (v (L-1+2)) at old
    have eq:v (L-1+2)=v 1:=by rw [show L-1+2=L+1 by dsimp [L];omega];exact congrArg c.next ret
    rwa [eq] at old
  let free(t:V):Nat:=if ¬G a t ∧ ¬G b t then 1 else 0
  have localSum(t:V)(m:t∈c.s):val G a t+val G b t+free t=1:=by
    have d:=dis t m;by_cases aa:G a t <;> by_cases bb:G b t <;> simp_all [val,flagEdge,free]
  have tot:=sumCong c.s localSum
  have ones(l:List V):sumOn l (fun _=>1)=l.length:=by induction l with|nil=>rfl|cons a l ih=>change 1+sumOn l _=l.length+1;omega
  rw [sumAdd,sumAdd,ones,c.len] at tot
  have A:sumOn c.s (val G a)=degOn G f.a c.s:=sumMark ..;have B:sumOn c.s (val G b)=degOn G f.b c.s:=sumMark ..
  have total:sumOn c.s free=2:=by omega
  have f0:free (v 0)=1:=by have :=hole.1;change ¬G a (v 0) at this;simp [free,z0,this]
  have f1:free (v 1)=1:=by have :=hole.2;change ¬G a (v 1) at this;simp [free,z1,this]
  refine ⟨t,mt,fun i hi=>⟨Avec i hi,?_⟩⟩
  by_cases i0:i=0
  · subst i;simpa using z0
  by_cases i1:i=1
  · subst i;simpa using z1
  have crossAt:G a (v i) ∨ G b (v i):=by
    by_cases p:G a (v i)
    · exact .inl p
    · right;apply Classical.byContradiction;intro q
      have add:=threeTerms c.s free (m 0) (m 1) (m i)
        (fun e=>by have:=inj 0 1 (by dsimp [L];omega) (by dsimp [L];omega) e;omega)
        (fun e=>by have:=inj 0 i (by dsimp [L];omega) hi e;omega)
        (fun e=>by have:=inj 1 i (by dsimp [L];omega) hi e;omega)
      have d:free (v i)=1:=by simp [free,p,q]
      rw [f0,f1,d,total] at add;omega
  have ex:=dis _ (m i);have char:=Avec i hi
  change G b (v i) ↔ _
  constructor
  · intro bh;have na:=fun (x:G a (v i))=>ex x bh;exact oddIndex i i0 i1 (fun q=>na (char.mpr q))
  · intro h;exact crossAt.resolve_left (fun a=>by have:=char.mp a;omega)
#print axioms middleWord
end A5.HFS

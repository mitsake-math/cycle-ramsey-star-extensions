import A5HFSSaturated
namespace A5.HFS
variable {V:Type} [DecidableEq V]
theorem twoTerms (l:List V)(p:V→Nat){x y:V}(mx:x∈l)(my:y∈l)(ne:x≠y):p x+p y≤sumOn l p:=by
  have perm:=List.perm_cons_erase mx
  have e:=sumPerm perm p
  have ymem: y∈l.erase x:=(List.mem_erase_of_ne (Ne.symm ne)).mpr my
  change sumOn l p=p x+sumOn (l.erase x) p at e
  rw [e];exact Nat.add_le_add_left (termLe _ _ ymem) _
theorem twoHoles {G:Graph V}{L:Nat}(c:Cycle G L){x u v:V}(mu:u∈c.s)(mv:v∈c.s)(ne:u≠v)
    (p:isHole c x u)(q:isHole c x v):2≤holes c x:=by
  classical
  have h:=twoTerms c.s (fun r=>if flagEdge G x r || flagEdge G x (c.next r) then 0 else 1) mu mv ne
  simpa [holes,flagEdge,p.1,p.2,q.1,q.2] using h
theorem noSharedOne {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(f:RimFrame G U n)
    (ban:¬Nonempty (Cycle G (n-1)))(low:holes f.c f.a≤1){t:V}(mt:t∈f.c.s)(a:G f.a t):¬G f.b t:=by
  intro b;let c:=f.c;let g:=iterateStep c.next t;let L:=n-2
  have mm(i:Nat):g i∈c.s:=traceInside c mt i
  have ⟨ret,nd,_⟩:=cycleTrace c mt
  have end0:g L=t:=ret
  have e1:c.next (g (L-2))=g (L-1):=by change g (L-2+1)=_;rw [show L-2+1=L-1 by dsimp [L];omega]
  have e2:c.next (g (L-1))=t:=by change g (L-1+1)=_;rw [show L-1+1=L by dsimp [L];omega,end0]
  obtain ⟨ind,_,cross,back,_⟩:=outsideRules sg big f ban
  have earlier:isHole c f.a (g (L-2)):=by
    refine ⟨fun h=>cross _ (mm _) h (by change G f.b (c.next (c.next (g (L-2))));rw [e1,e2];exact b),?_⟩
    rw [e1];exact fun h=>ind _ (mm _) h (e2.symm ▸ a)
  have later:isHole c f.a (g 1):=⟨ind t mt a,back t mt b⟩
  have dist:g (L-2)≠g 1:=fun eq=>by
    have h:=injectionRange nd (i:=L-2) (j:=1) (by dsimp [L];omega) (by omega) eq;dsimp [L] at h;omega
  have h:=twoHoles c (mm _) (mm _) dist earlier later;change holes c f.a≤1 at low;omega

theorem oddHighImpossible {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(odd:n%2=1)
    (f:RimFrame G U n)(ban:¬Nonempty (Cycle G (n-1)))
    (high:n-1≤degOn G f.a U+degOn G f.b U):False:=by
  classical
  let c:=f.c;let a:=f.a;let b:=f.b;let L:=n-2
  have no:¬Nonempty (Cycle G ((n-2)+1)):=by rwa [show n-2+1=n-1 by omega]
  obtain ⟨da,db⟩:=rimDegree sg f
  have h1:=holeIdentity sg c (by omega) no f.oa;have h2:=holeIdentity sg c (by omega) no f.ob
  change degOn G f.a U=1+degOn G f.a c.s at da;change degOn G f.b U=1+degOn G f.b c.s at db
  have za:holes c a=1:=by change holes c f.a=1;omega
  have zb:holes c b=1:=by change holes c f.b=1;omega
  have dis(t:V)(mt:t∈c.s)(ax:G a t):¬G b t:=noSharedOne sg big f ban (by change holes c a≤1;omega) mt ax
  let free(t:V):Nat:=if ¬G a t ∧ ¬G b t then 1 else 0
  have localSum(t:V)(m:t∈c.s):val G a t+val G b t+free t=1:=by
    have d:=dis t m;by_cases aa:G a t <;> by_cases bb:G b t <;> simp_all [val,flagEdge,free]
  have totals:=sumCong c.s localSum
  have ones(l:List V):sumOn l (fun _=>1)=l.length:=by induction l with|nil=>rfl|cons a l ih=>change 1+sumOn l _=l.length+1;omega
  rw [sumAdd,sumAdd,ones,c.len] at totals
  have A:sumOn c.s (val G a)=degOn G f.a c.s:=sumMark ..;have B:sumOn c.s (val G b)=degOn G f.b c.s:=sumMark ..
  rw [A,B] at totals
  have single:sumOn c.s free=1:=by change holes c f.a=1 at za;change holes c f.b=1 at zb;omega
  have existsFree:∃t,t∈c.s ∧ ¬G a t ∧ ¬G b t:=by
    apply Classical.byContradiction;intro none
    have h:=sumConstantLe c.s free 0 (fun t m=>by have z:¬(¬G a t ∧ ¬G b t):=fun q=>none ⟨t,m,q⟩;simp [free,z]);omega
  obtain ⟨t,mt,at0,bt0⟩:=existsFree
  have covered(x:V)(m:x∈c.s)(ne:x≠t):G a x ∨ G b x:=by
    by_cases aa:G a x
    · exact .inl aa
    · right;apply Classical.byContradiction;intro bb;have z:=twoTerms c.s free m mt ne
      simp [free,aa,bb,at0,bt0,single] at z
  have ⟨p,mp,bp⟩:=incoming c t mt
  have pt:p≠t:=by intro e;have ff:c.next t=t:=e ▸ bp;exact sg.1 _ (ff ▸ c.edge t mt)
  have nt:c.next t≠t:=fun eq=>sg.1 _ (eq ▸ c.edge t mt)
  have pn:=covered p mp pt;have nn:=covered (c.next t) (c.inside _ mt) nt
  obtain ⟨_,_,cross,back,_⟩:=outsideRules sg big f ban
  rcases pn with ap|bp' <;> rcases nn with an|bn
  · have u:=dis _ mp ap;have v:=dis _ (c.inside _ mt) an
    have hh:=twoHoles c mp mt pt (x:=b) ⟨u,by simpa only [bp] using bt0⟩ ⟨bt0,v⟩;omega
  · exact cross _ mp ap (by change G b (c.next (c.next p));rw [bp];exact bn)
  · exact back _ mp bp' (by change G a (c.next (c.next p));rw [bp];exact an)
  · have u:¬G a p:=fun aa=>dis _ mp aa bp';have v:¬G a (c.next t):=fun aa=>dis _ (c.inside _ mt) aa bn
    have hh:=twoHoles c mp mt pt (x:=a) ⟨u,by simpa only [bp] using at0⟩ ⟨at0,v⟩;omega
#print axioms oddHighImpossible
end A5.HFS

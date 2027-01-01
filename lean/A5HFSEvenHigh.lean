import A5HFSDoubleSplice
namespace A5.HFS
variable {V:Type} [DecidableEq V]
private theorem colorFrame {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(f:RimFrame G U n)
  (supp:∀x y,G x y→x∈U ∧ y∈U)(dis:∀x,x∈f.c.s→G f.b x→¬G f.a x)
  (cut:∀x y,x∈f.c.s→y∈f.c.s→G x y→¬(G f.a x ↔ G f.a y)):BipartiteOn G:=by
  let a:=f.a;let b:=f.b;let c:=f.c
  let col(x:V):Bool:=if x=a then false else if x=b then true else flagEdge G a x
  have ab:a≠b:=f.ne
  have ca:col a=false:=by simp [col]
  have cb:col b=true:=by simp [col,Ne.symm ab]
  have cr(x:V)(m:x∈c.s):col x=flagEdge G a x:=by
    have oa:a∉c.s:=f.oa;have ob:b∉c.s:=f.ob
    have xa:x≠a:=fun e=>oa (e ▸ m);have xb:x≠b:=fun e=>ob (e ▸ m);simp [col,xa,xb]
  have casesU(x:V)(m:x∈U):x=a ∨ x=b ∨ x∈c.s:=by simpa only [List.mem_cons] using f.part.mem_iff.mpr m
  refine ⟨col,?_⟩;intro x y ed
  obtain ⟨mx,my⟩:=supp _ _ ed
  rcases casesU x mx with rfl|rfl|xi <;> rcases casesU y my with rfl|rfl|yi
  · exact (sg.1 _ ed).elim
  · simp [ca,cb]
  · simp [ca,cr _ yi,flagEdge,ed]
  · simp [ca,cb]
  · exact (sg.1 _ ed).elim
  · simp [cb,cr _ yi,flagEdge,dis _ yi ed,a]
  · simp [ca,cr _ xi,flagEdge,sg.2 _ _ ed]
  · simp [cb,cr _ xi,flagEdge,dis _ xi (sg.2 _ _ ed),a]
  · rw [cr _ xi,cr _ yi];simp [flagEdge];exact cut _ _ xi yi ed
theorem fullSideHigh {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)
    (supp:∀x y,G x y→x∈U ∧ y∈U)(f:RimFrame G U n)(ban:¬Nonempty (Cycle G (n-1)))
    (high:n-1≤degOn G f.a U+degOn G f.b U)(full:holes f.c f.a=0):BipartiteOn G:=by
  classical
  let c:=f.c;let a:=f.a;let b:=f.b;let L:=n-2
  have no:¬Nonempty (Cycle G (L+1)):=by rwa [show L+1=n-1 by dsimp [L];omega]
  have dis(t:V)(m:t∈c.s)(ax:G a t):¬G b t:=noSharedOne sg big f ban (by omega) m ax
  have pa(x:V)(m:x∈c.s):G a (c.next x) ↔ ¬G a x:=phase sg c (by omega) no f.oa full m
  let free(t:V):Nat:=if ¬G a t ∧ ¬G b t then 1 else 0
  have localSum(t:V)(m:t∈c.s):val G a t+val G b t+free t=1:=by
    have d:=dis t m;by_cases aa:G a t <;> by_cases bb:G b t <;> simp_all [val,flagEdge,free]
  have totals:=sumCong c.s localSum
  have ones(l:List V):sumOn l (fun _=>1)=l.length:=by induction l with|nil=>rfl|cons a l ih=>change 1+sumOn l _=l.length+1;omega
  rw [sumAdd,sumAdd,ones,c.len] at totals
  have A:sumOn c.s (val G a)=degOn G f.a c.s:=sumMark ..;have B:sumOn c.s (val G b)=degOn G f.b c.s:=sumMark ..
  rw [A,B] at totals;obtain ⟨da,db⟩:=rimDegree sg f
  change degOn G f.a U=1+degOn G f.a c.s at da;change degOn G f.b U=1+degOn G f.b c.s at db
  have one:sumOn c.s free≤1:=by omega
  have unique{x y:V}(mx:x∈c.s)(my:y∈c.s)(fx:¬G a x ∧ ¬G b x)(fy:¬G a y ∧ ¬G b y):x=y:=by
    apply Classical.byContradiction;intro ne;have h:=twoTerms c.s free mx my ne
    have ex:free x=1:=by simp [free,fx]
    have ey:free y=1:=by simp [free,fy]
    rw [ex,ey] at h;omega
  have missing(t:V)(m:t∈c.s)(h:¬stitch c a b t):
      (¬G a t ∧ ¬G b t) ∨ (¬G a (c.next t) ∧ ¬G b (c.next t)):=by
    by_cases ax:G a t
    · right;refine ⟨fun q=>(pa t m).mp q ax,fun q=>h (.inl ⟨ax,q⟩)⟩
    · left;exact ⟨ax,fun q=>h (.inr ⟨q,(pa t m).mpr ax⟩)⟩
  have no2(x:V)(mx:x∈c.s):¬G x (c.next (c.next x)):=by
    intro ch;let g:=iterateStep c.next x
    have m(i:Nat):g i∈c.s:=traceInside c mx i
    obtain ⟨_,nd,_⟩:=cycleTrace c mx
    have cannot (j:Nat)(lo:3≤j)(hi:j+2≤L):¬stitch c a b (g j):=fun h=>no (stitchAndSkip sg c mx f.oa f.ob f.ab ch lo hi h)
    have m3:=missing _ (m 3) (cannot 3 (by decide) (by dsimp [L];omega))
    have m5:=missing _ (m 5) (cannot 5 (by decide) (by dsimp [L];omega))
    change (_ ∨ (¬G a (g 4) ∧ ¬G b (g 4))) at m3
    change (_ ∨ (¬G a (g 6) ∧ ¬G b (g 6))) at m5
    have diff(i j:Nat)(x:i≤4)(y:5≤j)(z:j≤6)(p:¬G a (g i) ∧ ¬G b (g i))(q:¬G a (g j) ∧ ¬G b (g j)):False:=by
      have eq:=unique (m i) (m j) p q;have e:=injectionRange nd (i:=i) (j:=j) (by omega) (by omega) eq;omega
    rcases m3 with p|p <;> rcases m5 with q|q <;> exact diff _ _ (by decide) (by decide) (by decide) p q
  apply colorFrame sg f supp (fun x m bx ax=>dis x m ax bx)
  intro x y mx my ed equal
  have xy:x≠y:=fun h=>sg.1 y (h ▸ ed)
  obtain ⟨px,mpx,sx⟩:=incoming c x mx;obtain ⟨py,mpy,sy⟩:=incoming c y my
  have pne:px≠py:=fun h=>xy (sx.symm.trans ((congrArg c.next h).trans sy))
  have e:G (c.next px) (c.next py):=by rw [sx,sy];exact ed
  by_cases ax:G a x
  · have ay:=equal.mp ax
    have pnax:¬G a px:=(pa px mpx).mp (sx.symm ▸ ax)
    have pnay:¬G a py:=(pa py mpy).mp (sy.symm ▸ ay)
    have snax:¬G a (c.next x):=fun h=>(pa x mx).mp h ax
    have snay:¬G a (c.next y):=fun h=>(pa y my).mp h ay
    have prev:¬G b px ∨ ¬G b py:=by
      by_cases bp:G b px
      · exact .inr (fun bq=>successorsApart sg c (by omega) no f.ob mpx mpy pne bp bq e)
      · exact .inl bp
    have suc:¬G b (c.next x) ∨ ¬G b (c.next y):=by
      let rev:=reverseCycle sg c
      have mrx:c.next x∈rev.s:=c.inside x mx;have mry:c.next y∈rev.s:=c.inside y my
      have ne:c.next x≠c.next y:=fun h=>xy ((c.inv x mx).symm.trans ((congrArg c.prev h).trans (c.inv y my)))
      have rr:G (rev.next (c.next x)) (rev.next (c.next y)):=by change G (c.prev (c.next x)) (c.prev (c.next y));rw [c.inv x mx,c.inv y my];exact ed
      by_cases bx:G b (c.next x)
      · exact .inr (fun byy=>successorsApart sg rev (by omega) no f.ob mrx mry ne bx byy rr)
      · exact .inl bx
    have pxx:px≠c.next x:=by have eq:=c.inv px mpx;rw [sx] at eq;exact fun h=>c.diff x mx (h.symm.trans eq.symm)
    have pyy:py≠c.next y:=by have eq:=c.inv py mpy;rw [sy] at eq;exact fun h=>c.diff y my (h.symm.trans eq.symm)
    have pxy:px≠c.next y:=by intro h;have z:(c.next (c.next y))=x:=(congrArg c.next h).symm.trans sx;exact no2 y my (z.symm ▸ sg.2 _ _ ed)
    have pyx:py≠c.next x:=by intro h;have z:(c.next (c.next x))=y:=(congrArg c.next h).symm.trans sy;exact no2 x mx (z.symm ▸ ed)
    rcases prev with p|p <;> rcases suc with s|s
    · exact pxx (unique mpx (c.inside x mx) ⟨pnax,p⟩ ⟨snax,s⟩)
    · exact pxy (unique mpx (c.inside y my) ⟨pnax,p⟩ ⟨snay,s⟩)
    · exact pyx (unique mpy (c.inside x mx) ⟨pnay,p⟩ ⟨snax,s⟩)
    · exact pyy (unique mpy (c.inside y my) ⟨pnay,p⟩ ⟨snay,s⟩)
  · have ay:¬G a y:=fun q=>ax (equal.mpr q)
    have ap:G a px:=Classical.byContradiction (fun h=>ax (sx ▸ (pa px mpx).mpr h))
    have aq:G a py:=Classical.byContradiction (fun h=>ay (sy ▸ (pa py mpy).mpr h))
    exact successorsApart sg c (by omega) no f.oa mpx mpy pne ap aq e
#print axioms fullSideHigh
end A5.HFS

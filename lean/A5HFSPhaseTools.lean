import A5HFSAround
namespace A5.HFS
variable {V:Type} [DecidableEq V]
def Free {G:Graph V}{U:List V}{n:Nat}(f:RimFrame G U n)(t:V):Prop:=¬G f.a t ∧ ¬G f.b t
theorem atMostTwoFree {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(f:RimFrame G U n)(p:Phase f)(mid:exteriorSum f=n-2)
    {x y z:V}(mx:x∈f.c.s)(my:y∈f.c.s)(mz:z∈f.c.s)(xy:x≠y)(xz:x≠z)(yz:y≠z)(fx:Free f x)(fy:Free f y)(fz:Free f z):False:=by
  classical
  let E(t:V):Nat:=if Free f t then 1 else 0
  have localSum(t:V)(m:t∈f.c.s):val G f.a t+val G f.b t+E t=1:=by
    have no(ap:G f.a t)(bp:G f.b t):False:=by have a:=p.sideA _ m ap;have b:=p.sideB _ m bp;rw [a] at b;contradiction
    by_cases aa:G f.a t <;> by_cases bb:G f.b t <;> simp_all [val,flagEdge,E,Free]
  have ones(l:List V):sumOn l (fun _=>1)=l.length:=by induction l with|nil=>rfl|cons a l ih=>change 1+sumOn l _=l.length+1;omega
  have hz:=sumCong f.c.s localSum
  rw [sumAdd,sumAdd,ones,f.c.len] at hz
  have ⟨da,db⟩:=rimDegree sg f;change degOn G f.a U+degOn G f.b U=n-2 at mid
  have sa:sumOn f.c.s (val G f.a)=degOn G f.a f.c.s:=sumMark ..
  have sb:sumOn f.c.s (val G f.b)=degOn G f.b f.c.s:=sumMark ..
  have th:=threeTerms f.c.s E mx my mz xy xz yz
  rw [show E x=1 by simp [E,fx],show E y=1 by simp [E,fy],show E z=1 by simp [E,fz]] at th;omega
theorem phaseNoTwo {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(f:RimFrame G U n)(p:Phase f)
    (mid:exteriorSum f=n-2)(ban:¬Nonempty (Cycle G (n-1))){x:V}(mx:x∈f.c.s):¬G x (f.c.next (f.c.next x)):=by
  classical
  intro ch
  let c:=f.c;let L:=n-2;let v:=iterateStep c.next x
  have no:¬Nonempty (Cycle G (L+1)):=by rwa [show L+1=n-1 by dsimp [L];omega]
  have m(i:Nat):v i∈c.s:=traceInside c mx i
  obtain ⟨_,nd,_⟩:=cycleTrace c mx
  have missing(i:Nat)(lo:3≤i)(hi:i+2≤L):∃j,i≤j ∧ j≤i+1 ∧ Free f (v j):=by
    have noSt:¬stitch c f.a f.b (v i):=fun h=>no (stitchAndSkip sg c mx f.oa f.ob f.ab ch lo hi h)
    by_cases h:Free f (v i)
    · exact ⟨i,Nat.le_refl _,by omega,h⟩
    · refine ⟨i+1,by omega,Nat.le_refl _,?_⟩
      have flip:=p.flip _ (m i)
      have hA: G f.a (v i) → Free f (v (i+1)):=by
        intro aa
        exact ⟨fun e=>by have t:=p.sideA _ (m i) aa;have s:=p.sideA _ (m (i+1)) e;change p.side (v (i+1))=(!p.side (v i)) at flip;simp_all,fun e=>noSt (.inl ⟨aa,e⟩)⟩
      by_cases aa:G f.a (v i)
      · exact hA aa
      · have bb:G f.b (v i):=Classical.byContradiction (fun not=>h ⟨aa,not⟩)
        exact ⟨fun e=>noSt (.inr ⟨bb,e⟩),fun e=>by have t:=p.sideB _ (m i) bb;have s:=p.sideB _ (m (i+1)) e;change p.side (v (i+1))=(!p.side (v i)) at flip;simp_all⟩
  obtain ⟨i,lo,hi,fi⟩:=missing 3 (by decide) (by dsimp [L];omega)
  obtain ⟨j,lj,hj,fj⟩:=missing 5 (by decide) (by dsimp [L];omega)
  obtain ⟨k,lk,hk,fk⟩:=missing 7 (by decide) (by dsimp [L];omega)
  have ne(i j:Nat)(bi:i<L)(bj:j<L)(diff:i≠j):v i≠v j:=fun e=>diff (injectionRange nd bi bj e)
  exact atMostTwoFree sg f p mid (m _) (m _) (m _) (ne _ _ (by dsimp [L];omega) (by dsimp [L];omega) (by omega))
    (ne _ _ (by dsimp [L];omega) (by dsimp [L];omega) (by omega)) (ne _ _ (by dsimp [L];omega) (by dsimp [L];omega) (by omega)) fi fj fk

def reverseFrame {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(f:RimFrame G U n):RimFrame G U n:={f with c:=reverseCycle sg f.c}
def reversePhase {G:Graph V}(sg:Simple G){U:List V}{n:Nat}{f:RimFrame G U n}(p:Phase f):Phase (reverseFrame sg f) where
  side:=p.side
  flip t mt:=by
    obtain ⟨q,mq,eq⟩:=incoming f.c t mt
    have h:=p.flip q mq;have e:=f.c.inv q mq
    change p.side (f.c.prev t)=(!p.side t)
    rw [←eq,e,h,Bool.not_not]
  sideA:=p.sideA
  sideB:=p.sideB
def swapPhase {G:Graph V}(sg:Simple G){U:List V}{n:Nat}{f:RimFrame G U n}(p:Phase f):Phase (swapPair sg f) where
  side x:=(!p.side x)
  flip t m:=congrArg Bool.not (p.flip _ m)
  sideA t m h:=by simp [p.sideB _ m h]
  sideB t m h:=by simp [p.sideA _ m h]
#print axioms phaseNoTwo
end A5.HFS

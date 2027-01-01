import A5HFSThreeCases
namespace A5.HFS
variable {V:Type} [DecidableEq V]
def bit (b:Bool):Nat:=if b then 1 else 0
def code (x y:Bool):Nat:=bit x+2*bit y
def dual (a b c d:Bool):Bool:=(a && d)||(b && c)
def legal3 (a b c d e f:Bool):Bool:=!((a && c)||(b && d)||(c && e)||(d && f)||dual a b e f)
def gap (a b c d:Bool):Nat:=if dual a b c d then 0 else 1
private def label:Nat→Nat
  | 0 => 7
  | 1 => 6
  | 2 => 6
  | 3 => 5
  | 4 => 4
  | 6 => 3
  | 8 => 4
  | 9 => 3
  | 12 => 2
  | 16 => 4
  | 17 => 2
  | 24 => 2
  | 32 => 4
  | 34 => 2
  | 36 => 2
  | _=>0
def potential (a b c d e f:Bool):Nat:=label (16*code a b+4*code c d+code e f)
theorem localBudget : ∀a b c d e f g h:Bool,legal3 a b c d e f=true → legal3 c d e f g h=true →
    2*gap a b g h+5*(bit a+bit b)+potential a b c d e f≤5+potential c d e f g h:=by decide
omit [DecidableEq V] in
private theorem sumScale(l:List V)(g:V→Nat)(k:Nat):sumOn l (fun t=>k*g t)=k*sumOn l g:=by
  induction l with|nil=>simp [sumOn]|cons a l ih=>change k*g a+sumOn l _=k*(g a+sumOn l g);rw [ih,Nat.mul_add]
omit [DecidableEq V] in
private theorem sumFlat(l:List V)(k:Nat):sumOn l (fun _=>k)=l.length*k:=by
  induction l with|nil=>simp [sumOn]|cons a l ih=>change k+sumOn l _=(l.length+1)*k;rw [ih,Nat.succ_mul];omega
omit [DecidableEq V] in
private theorem sumCmp(l:List V)(g h:V→Nat)(le:∀t,t∈l → g t≤h t):sumOn l g≤sumOn l h:=by
  induction l with|nil=>exact Nat.le_refl _|cons a l ih=>exact Nat.add_le_add (le _ (List.mem_cons_self ..)) (ih (fun x m=>le x (List.mem_cons_of_mem _ m)))
noncomputable def gapAt {G:Graph V}{U:List V}{n:Nat}(f:RimFrame G U n)(t:V):Nat:=
  gap (flagEdge G f.a t) (flagEdge G f.b t) (flagEdge G f.a (iterateStep f.c.next t 3)) (flagEdge G f.b (iterateStep f.c.next t 3))
theorem gapBudget {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(f:RimFrame G U n)(ban:¬Nonempty (Cycle G (n-1))):
    2*sumOn f.c.s (gapAt f)+5*(degOn G f.a f.c.s+degOn G f.b f.c.s)≤5*(n-2):=by
  let c:=f.c;let a:=flagEdge G f.a;let b:=flagEdge G f.b
  let p(t:V):=potential (a t) (b t) (a (c.next t)) (b (c.next t)) (a (c.next (c.next t))) (b (c.next (c.next t)))
  obtain ⟨aa,bb,ab,ba,_⟩:=outsideRules sg big f ban
  have legal(t:V)(mt:t∈c.s):legal3 (a t) (b t) (a (c.next t)) (b (c.next t)) (a (c.next (c.next t))) (b (c.next (c.next t)))=true:=by
    have i:=aa t mt;have j:=bb t mt;have k:=aa _ (c.inside _ mt);have l:=bb _ (c.inside _ mt);have h:=ab t mt;have r:=ba t mt
    simp only [a,b,c,legal3,dual,flagEdge,Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_false_imp] <;> simp_all [flagEdge,c]
  have atT(t:V)(mt:t∈c.s):2*gapAt f t+5*marks G f.a f.b t+p t≤5+p (c.next t):=
    localBudget _ _ _ _ _ _ _ _ (legal t mt) (legal _ (c.inside _ mt))
  have tot:=sumCmp c.s _ _ atT
  simp only [sumAdd,sumScale,sumFlat,marksSum,cycSumNext c p,c.len] at tot
  change 2*sumOn c.s (gapAt f)+5*(degOn G f.a c.s+degOn G f.b c.s)≤5*(n-2);omega
theorem lowBoth {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(f:RimFrame G U n)(mx:IsMaximum f)
    (low:exteriorSum f=n-3)(dense:(n-1)*(n-1)+4<4*edgeCount G U):Nonempty (Cycle G (n-1)):=by
  classical
  apply Classical.byContradiction;intro ban
  let c:=f.c;let d(t:V):=degOn G t U
  have budget:=gapBudget sg big f ban
  obtain ⟨da,db⟩:=rimDegree sg f
  have lo:degOn G f.a U+degOn G f.b U=n-3:=low
  have count:sumOn c.s (gapAt f)≤7:=by change sumOn f.c.s (gapAt f)≤7;omega
  have localB(t:V)(mt:t∈c.s):d (c.next t)+d (c.next (c.next t))≤(n-3)+3*gapAt f t:=by
    let z:=iterateStep c.next t 3
    by_cases h:(G f.a t ∧ G f.b z) ∨ (G f.b t ∧ G f.a z)
    · have b:=rotatePair sg f big mx _ mt h;rw [low] at b;change d (c.next t)+d (c.next (c.next t))≤n-3 at b;omega
    · have g:gapAt f t=1:=by
        by_cases a:G f.a t <;> by_cases b:G f.b t <;> by_cases e:G f.a z <;> by_cases r:G f.b z <;>
          simp_all [gapAt,gap,dual,flagEdge,z,c]
      have cap:=rimCap sg big f ban (c.inside _ mt);change d (c.next t)+d (c.next (c.next t))≤n at cap;omega
  have total:=sumCmp c.s _ _ localB
  have dbl:sumOn c.s (fun t=>d (c.next (c.next t)))=sumOn c.s d:=(cycSumNext c (fun t=>d (c.next t))).trans (cycSumNext c d)
  simp only [sumAdd,sumFlat,sumScale,cycSumNext c d,dbl,c.len] at total
  have whole:=sumPerm f.part d
  change degOn G f.a U+ (degOn G f.b U+sumOn c.s d)=sumOn U (fun t=>degOn G t U) at whole
  rw [handshake G sg] at whole
  let q:=n-3;have nf:n=q+3:=by dsimp [q];omega
  have prod:(n-2)*(n-3)=q*q+q:=by change (n-2)*q=_;rw [show n-2=q+1 by dsimp [q];omega,Nat.add_mul,Nat.one_mul]
  rw [prod] at total
  rw [show n-1=q+2 by dsimp [q];omega,Nat.add_mul,Nat.mul_add,Nat.mul_add] at dense
  by_cases sm:n=15
  · have eq:q=12:=by omega
    have sq:q*q=144:=by rw [eq]
    omega
  · omega
#print axioms localBudget
#print axioms gapBudget
#print axioms lowBoth
end A5.HFS

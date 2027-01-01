import A5HFSProfile
namespace A5.HFS
variable {V:Type} [DecidableEq V]
private def splice (t i:Nat):Nat:=if i=0 then 0 else if i≤t then t+1-i else i+1
theorem crossed {G:Graph V}(sg:Simple G){n:Nat}(c:Cycle G n)(a:V)(ma:a∈c.s)(big:6≤n)
    {t:Nat}(lo:1≤t)(hi:t+3≤n)(p:G a (iterateStep c.next a t))
    (q:G (c.next a) (iterateStep c.next a (t+2))):Nonempty (Cycle G (n-1)):=by
  let f:=iterateStep c.next a
  have ⟨ret,nd,_⟩:=cycleTrace c ma
  have r:f n=f 0:=ret
  have edge(i:Nat):G (f i) (f (i+1)):=c.edge _ (traceInside c ma _)
  let g(i:Nat):=f (splice t i)
  apply fromRun g (by omega)
  · simpa [g,splice,show n-1≠0 by omega,show ¬n-1≤t by omega,show n-1+1=n by omega] using r
  · intro i j bi bj eq
    have bound (x:Nat)(h:x<n-1):splice t x<n:=by unfold splice;split <;> first | split <;> omega | omega
    have ij:=injectionRange nd (bound i bi) (bound j bj) eq
    unfold splice at ij;split at ij <;> split at ij <;> first | omega | split at ij <;> first | omega | split at ij <;> omega
  · intro i bi
    by_cases z:i=0
    · subst i;simpa [g,splice,lo,f] using p
    by_cases lt:i<t
    · have e:=sg.2 _ _ (edge (t-i))
      simpa [g,splice,z,show i≤t by omega,show i+1≤t by omega,show t+1-i=t-i+1 by omega,show t+1-(i+1)=t-i by omega] using e
    by_cases eq:i=t
    · subst i;simpa [g,splice,show t≠0 by omega,show t+1-t=1 by omega,show ¬t+1≤t by omega,Nat.add_assoc,f,iterateStep] using q
    · simpa [g,splice,z,show ¬i≤t by omega,show ¬i+1≤t by omega,Nat.add_assoc] using edge (i+1)
theorem noDistanceTwo {G:Graph V}{n:Nat}(c:Cycle G n)(big:5≤n)(ban:¬Nonempty (Cycle G (n-1))) {u:V}(mu:u∈c.s):
    ¬G u (c.next (c.next u)):=by
  intro e;have z:=replaceArc c mu (d:=2) (by omega) (by omega) [] (by simp) (by simp) e (by simp;omega)
  exact ban (by simpa [show n-2+1=n-1 by omega] using z)
theorem noBoth {G:Graph V}(sg:Simple G){n:Nat}(c:Cycle G n)(big:6≤n)
    (ban:¬Nonempty (Cycle G (n-1))){a y:V}(ma:a∈c.s)(my:y∈c.s):
    G a y → ¬G (c.next a) (c.next (c.next y)):=by
  let f:=iterateStep c.next a
  obtain ⟨ret,_,onto⟩:=cycleTrace c ma
  obtain ⟨t,mt,rfl⟩:=List.mem_map.mp ((onto y).mp my)
  have lt:=List.mem_range.mp mt
  intro e g
  change G a (f t) at e
  change G (c.next a) (f (t+2)) at g
  by_cases z:t=0
  · subst t;exact sg.1 _ e
  by_cases end1:t+1=n
  · have q:f (t+2)=c.next a:=by change c.next (f (t+1))=c.next a;rw [end1];exact congrArg c.next ret
    rw [q] at g;exact sg.1 _ g
  by_cases end2:t+2=n
  · have eq:c.next (c.next (f t))=a:=by change f (t+2)=a;rw [end2];exact ret
    have no:=noDistanceTwo c (by omega) ban (traceInside c ma t);rw [eq] at no;exact no (sg.2 _ _ e)
  exact ban (crossed sg c a ma big (by omega) (by omega) e g)
noncomputable def val (G:Graph V)(a b:V):Nat:=if flagEdge G a b then 1 else 0
noncomputable def slot {G:Graph V}{n:Nat}(c:Cycle G n)(a y:V):Nat:=val G a y+val G (c.next a) (c.next (c.next y))
theorem slotBound {G:Graph V}(sg:Simple G){n:Nat}(c:Cycle G n)(big:6≤n)(ban:¬Nonempty (Cycle G (n-1)))
    {a y:V}(ma:a∈c.s)(my:y∈c.s):slot c a y≤1:=by
  classical
  have h:=noBoth sg c big ban ma my
  by_cases x:G a y <;> by_cases z:G (c.next a) (c.next (c.next y)) <;> simp_all [slot,val,flagEdge]
omit [DecidableEq V] in
theorem slotSum {G:Graph V}{n:Nat}(c:Cycle G n)(a:V):sumOn c.s (slot c a)=rimSum c a:=by
  classical
  have h1:=cycSumNext c (fun y=>val G (c.next a) (c.next y))
  have h2:=cycSumNext c (val G (c.next a))
  unfold slot rimSum;rw [sumAdd,h1,h2];unfold val;rw [sumMark,sumMark]
theorem hfsLemmaThreeBound {G:Graph V}(sg:Simple G){n:Nat}(c:Cycle G n)(big:6≤n)(ban:¬Nonempty (Cycle G (n-1)))
    {a:V}(ma:a∈c.s):rimSum c a≤n:=by
  have h:=sumConstantLe c.s (slot c a) 1 (fun _ my=>slotBound sg c big ban ma my)
  simpa [slotSum,c.len] using h
theorem hfsLemmaFourActual {G:Graph V}(sg:Simple G){n:Nat}(c:Cycle G n)(big:6≤n)(ban:¬Nonempty (Cycle G (n-1)))
    (dense:n*(n-2)<4*edgeCount G c.s):
    ∃x,x∈c.s ∧ profile n (rimSum c x) (rimSum c (c.next (c.next x))) (rimSum c (c.next (c.next (c.next (c.next x))))):=
  hfsLemmaFour sg c big dense (fun _ m=>hfsLemmaThreeBound sg c big ban m)
#print axioms hfsLemmaThreeBound
#print axioms hfsLemmaFourActual
end A5.HFS

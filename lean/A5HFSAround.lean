import A5HFSEvenPhase
namespace A5.HFS
variable {V:Type} [DecidableEq V]
theorem aroundChord {G:Graph V}(sg:Simple G){L:Nat}(c:Cycle G L){t a b:V}(mt:t∈c.s)(oa:a∉c.s)(ob:b∉c.s)
    (ab:G a b){j:Nat}(lo:3≤j)(hi:j<L)(bt:G b t)(aa:G a (iterateStep c.next t (j-2)))
    (ch:G (c.next t) (iterateStep c.next t j)):Nonempty (Cycle G (L+1)):=by
  let v:=iterateStep c.next t
  let k(i:Nat):=if i=0 then 0 else if i≤j then j+1-i else i-1
  let g(i:Nat):=if i=1 then b else if i=2 then a else v (k i)
  have m(i:Nat):v i∈c.s:=traceInside c mt i
  obtain ⟨ret,nd,_⟩:=cycleTrace c mt
  have bound(i:Nat)(bi:i<L+1)(p:i≠1)(q:i≠2):k i<L:=by unfold k;split <;> first | split <;> omega | omega
  have inj(i h:Nat)(bi:i<L+1)(bh:h<L+1)(i1:i≠1)(i2:i≠2)(h1:h≠1)(h2:h≠2)(eq:v (k i)=v (k h)):i=h:=by
    have v:=injectionRange nd (bound i bi i1 i2) (bound h bh h1 h2) eq
    unfold k at v;split at v <;> split at v <;> first | omega | split at v <;> first | omega | split at v <;> omega
  have an(i:Nat):a≠v i:=fun e=>oa (e.symm ▸ m i)
  have bn(i:Nat):b≠v i:=fun e=>ob (e.symm ▸ m i)
  have ne:a≠b:=fun e=>sg.1 _ (e ▸ ab)
  apply fromRun g (by omega)
  · simpa [g,k,show L+1≠0 by omega,show L+1≠1 by omega,show L+1≠2 by omega,show ¬L+1≤j by omega] using ret
  · intro i h bi bh eq;by_cases i1:i=1 <;> by_cases i2:i=2 <;> by_cases h1:h=1 <;> by_cases h2:h=2 <;>
      simp [g,i1,i2,h1,h2,ne,Ne.symm ne,an,bn,fun x=>Ne.symm (an x),fun x=>Ne.symm (bn x)] at eq ⊢ <;> first | omega | exact inj _ _ bi bh i1 i2 h1 h2 eq
  · intro i bi;by_cases e:i=0
    · subst i;simpa [g,k,v,iterateStep] using sg.2 _ _ bt
    by_cases one:i=1
    · subst i;simpa [g] using sg.2 _ _ ab
    by_cases two:i=2
    · subst i;simpa [g,k,show 3≤j by omega,show j+1-3=j-2 by omega] using aa
    by_cases less:i<j
    · have edge:=c.edge _ (m (j+1-(i+1)));apply sg.2
      change G (g (i+1)) (g i)
      simpa [g,k,e,one,two,show i≤j by omega,show i+1≤j by omega,show i+1≠1 by omega,show i+1≠2 by omega,
        show j+1-(i+1)+1=j+1-i by omega,show j-i+1=j+1-i by omega] using (show G (v (j+1-(i+1))) (v (j+1-(i+1)+1)) from edge)
    by_cases eq:i=j
    · subst i;simpa [g,k,e,one,two,show j+1≠1 by omega,show j+1≠2 by omega,show ¬j+1≤j by omega,show j+1-j=1 by omega] using ch
    · simpa [g,k,e,one,two,show ¬i≤j by omega,show ¬i+1≤j by omega,show i+1≠1 by omega,show i+1≠2 by omega,
        show i-1+1=i by omega] using (show G (v (i-1)) (v (i-1+1)) from c.edge _ (m (i-1)))
#print axioms aroundChord
end A5.HFS

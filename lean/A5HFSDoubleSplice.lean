import A5HFSOddHigh
namespace A5.HFS
variable {V:Type} [DecidableEq V]
private def picked (f:Nat→V)(a b:V)(j i:Nat):V:=if i=j then a else if i=j+1 then b else f (if i=0 then 0 else if i<j then i+1 else i-1)
theorem stitchAndSkip {G:Graph V}(sg:Simple G){L:Nat}(c:Cycle G L){x a b:V}(mx:x∈c.s)
    (oa:a∉c.s)(ob:b∉c.s)(ab:G a b)(ch:G x (c.next (c.next x))){j:Nat}(lo:3≤j)(hi:j+2≤L)
    (s:stitch c a b (iterateStep c.next x j)):Nonempty (Cycle G (L+1)):=by
  let f:=iterateStep c.next x
  have ⟨ret,nd,_⟩:=cycleTrace c mx
  have m(i:Nat):f i∈c.s:=traceInside c mx i
  have edge(i:Nat):G (f i) (f (i+1)):=c.edge _ (m i)
  have run (a b:V)(oa:a∉c.s)(ob:b∉c.s)(ab:G a b)(pa:G a (f j))(qb:G b (f (j+1))):Nonempty (Cycle G (L+1)):=by
    have ne:a≠b:=fun e=>sg.1 _ (e ▸ ab)
    let k (i:Nat):=if i=0 then 0 else if i<j then i+1 else i-1
    have kb(i:Nat)(bi:i<L+1)(ni:i≠j)(nb:i≠j+1):k i<L:=by unfold k;split <;> first | split <;> omega | omega
    have inj(i h:Nat)(bi:i<L+1)(bh:h<L+1)(ni:i≠j)(mi:i≠j+1)(nh:h≠j)(mh:h≠j+1)(eq:f (k i)=f (k h)):i=h:=by
      have ij:=injectionRange nd (kb i bi ni mi) (kb h bh nh mh) eq;unfold k at ij;split at ij <;> split at ij <;> first | omega | split at ij <;> first | omega | split at ij <;> omega
    have an(i:Nat):f i≠a:=fun e=>oa (e ▸ m i);have bn(i:Nat):f i≠b:=fun e=>ob (e ▸ m i)
    let g:=picked f a b j
    apply fromRun g (by omega)
    · simpa [g,picked,show L+1≠j by omega,show L+1≠j+1 by omega,show ¬L+1<j by omega,show 0≠j by omega] using ret
    · intro i h bi bh eq;change (if i=j then a else if i=j+1 then b else f (k i))=(if h=j then a else if h=j+1 then b else f (k h)) at eq
      by_cases ij:i=j <;> by_cases i2:i=j+1 <;> by_cases hj:h=j <;> by_cases h2:h=j+1 <;> simp [ij,i2,hj,h2,ne,Ne.symm ne,an,bn,fun v=>Ne.symm (an v),fun v=>Ne.symm (bn v)] at eq ⊢ <;> first | omega | exact inj _ _ bi bh ij i2 hj h2 eq
    · intro i bi
      by_cases zi:i=0
      · subst i;simpa [g,picked,show 0≠j by omega,show 1≠j by omega,show 1≠j+1 by omega,show 1<j by omega,f,iterateStep] using ch
      by_cases bef:i+1<j
      · simpa [g,picked,show i≠j by omega,show i≠j+1 by omega,show i+1≠j by omega,show i+1≠j+1 by omega,zi,show i<j by omega,bef] using edge (i+1)
      by_cases toA:i+1=j
      · simpa [g,picked,show i≠j by omega,show i≠j+1 by omega,zi,show i<j by omega,toA] using sg.2 _ _ pa
      by_cases atA:i=j
      · subst i;simpa [g,picked,show j+1≠j by omega] using ab
      by_cases atB:i=j+1
      · subst i;simpa [g,picked,show j+1≠j by omega,show j+1+1≠j by omega,show j+1+1≠j+1 by omega,show ¬j+1+1<j by omega] using qb
      · simpa [g,picked,zi,atA,atB,show i+1≠j by omega,show i+1≠j+1 by omega,show ¬i<j by omega,show ¬i+1<j by omega,show i-1+1=i by omega] using edge (i-1)
  rcases s with ⟨u,v⟩|⟨u,v⟩
  · exact run a b oa ob ab u v
  · exact run b a ob oa (sg.2 _ _ ab) u v
#print axioms stitchAndSkip
end A5.HFS

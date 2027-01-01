import A5HFSForce
namespace A5.HFS
variable {V:Type} [DecidableEq V]
def without (U:List V)(a b:V):List V:=U.filter (fun x=>decide (x≠a ∧ x≠b))
def TwoOutside (G:Graph V)(U:List V)(n:Nat):Prop:=∃a b,a∈U ∧ b∈U ∧ a≠b ∧ G a b ∧
   n-3≤degOn G a U+degOn G b U ∧ Nonempty (Cycle (OnSet G (without U a b)) (n-2))
theorem chordLeavesPair {G:Graph V}{n:Nat}(c:Cycle G n)(big:6≤n){a:V}(ma:a∈c.s)
    (ch:G a (iterateStep c.next a 3)) (sum:n-3≤rimSum c (c.next a)):TwoOutside G c.s n:=by
  let f:=iterateStep c.next a
  have ⟨ret,nd,_⟩:=cycleTrace c ma
  let W:=without c.s (f 1) (f 2)
  have m(i:Nat):f i∈c.s:=traceInside c ma _
  have inj(i j:Nat)(bi:i<n)(bj:j<n)(eq:f i=f j):i=j:=injectionRange nd bi bj eq
  have mem(i:Nat)(bi:i<n)(n1:i≠1)(n2:i≠2):f i∈W:=by
    exact List.mem_filter.mpr ⟨m _,decide_eq_true ⟨fun e=>n1 (inj _ _ bi (by omega) e),fun e=>n2 (inj _ _ bi (by omega) e)⟩⟩
  have inside0:f 0∈W:=mem 0 (by omega) (by decide) (by decide)
  have rf:f n=f 0:=ret
  let key:=fun i:Nat=>if i=0 then 0 else i+2
  let g:=fun i=>f (key i)
  have bound (i:Nat)(h:i<n-2):key i<n:=by unfold key;split <;> omega
  have valid(i:Nat)(h:i<n-2):g i∈W:=by
    apply mem _ (bound i h) <;> unfold key <;> split <;> omega
  have gr:g (n-2)=g 0:=by simpa [g,key,show n-2≠0 by omega,show n-2+2=n by omega] using rf
  refine ⟨f 1,f 2,m _,m _,fun e=>by have:=inj 1 2 (by omega) (by omega) e;omega,c.edge _ (m 1),sum,?_⟩
  apply fromRun g (by omega) gr
  · intro i j bi bj eq;have ij:=inj (key i) (key j) (bound i bi) (bound j bj) eq;unfold key at ij;split at ij <;> split at ij <;> omega
  · intro i bi
    refine ⟨valid i bi,?_,?_⟩
    · by_cases last:i+1=n-2
      · rw [last,gr];exact inside0
      · exact valid _ (by omega)
    · by_cases z:i=0
      · subst i;exact ch
      · have ed:=c.edge _ (m (i+2));simpa [g,key,z,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,f,iterateStep] using ed
theorem hfsReduction {G:Graph V}(sg:Simple G){n:Nat}(c:Cycle G n)(big:7≤n)(ban:¬Nonempty (Cycle G (n-1)))
    (dense:n*(n-2)<4*edgeCount G c.s):TwoOutside G c.s n:=by
  obtain ⟨x,mx,prof⟩:=hfsLemmaFourActual sg c (by omega) ban dense
  let f:=iterateStep c.next x
  have m(i:Nat):f i∈c.s:=traceInside c mx i
  have ⟨ret,_,_⟩:=cycleTrace c mx
  have wrap(i:Nat):f (n+i)=f i:=by
    induction i with|zero=>simpa [f] using ret|succ i ih=>exact congrArg c.next ih
  have adv(i j:Nat):iterateStep c.next (f i) j=f (i+j):=iterateAdd .. 
  have h:=hfsLemmaThreeChords sg c big ban (m 2)
  have a:iterateStep c.next (f 2) (n-3)=f (n-1):=by rw [adv];congr 1;omega
  have b:iterateStep c.next (f 2) 4=f 6:=adv 2 4
  change (n≤rimSum c (f 2) → G (f 2) _ ∧ G (f 3) _) ∧ (n-1≤rimSum c (f 2) → G (f 2) _ ∨ G (f 3) _) at h
  rw [a,b] at h
  change profile n (rimSum c (f 0)) (rimSum c (f 2)) (rimSum c (f 4)) at prof
  have left (ch:G (f 2) (f (n-1)))(s:n-3≤rimSum c (f 0)):TwoOutside G c.s n:=by
    apply chordLeavesPair c (by omega) (m (n-1))
    · rw [adv,show n-1+3=n+2 by omega,wrap];exact sg.2 _ _ ch
    · have e:c.next (f (n-1))=f 0:=by change f (n-1+1)=f 0;rw [show n-1+1=n by omega];exact ret
      simpa [e] using s
  have right (ch:G (f 3) (f 6))(s:n-3≤rimSum c (f 4)):TwoOutside G c.s n:=chordLeavesPair c (by omega) (m 3) ch s
  rcases prof with ⟨mid,sl,sr⟩|⟨mid,sl|sr⟩
  · rcases h.2 mid with ch|ch
    · exact left ch sl
    · exact right ch sr
  · exact left (h.1 mid).1 sl
  · exact right (h.1 mid).2 sr
#print axioms hfsReduction
end A5.HFS

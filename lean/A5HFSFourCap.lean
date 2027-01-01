import A5HFSMiddleWord
namespace A5.HFS
variable {V:Type} [DecidableEq V]
theorem skipPair {G:Graph V}{n:Nat}(c:Cycle G n)(big:6≤n){a:V}(ma:a∈c.s)
    (ch:G a (iterateStep c.next a 3)):
    Nonempty (Cycle (OnSet G (without c.s (c.next a) (c.next (c.next a)))) (n-2)):=by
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
  change Nonempty (Cycle (OnSet G W) (n-2))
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
theorem chordCap {G:Graph V}{n:Nat}{U:List V}(f:RimFrame G U n)(mx:IsMaximum f)
    (c:Cycle G n)(p:c.s.Perm U)(big:6≤n){a:V}(ma:a∈c.s)
    (ch:G a (iterateStep c.next a 3)):rimSum c (c.next a)≤exteriorSum f:=by
  apply Classical.byContradiction;intro fail
  let v:=iterateStep c.next a
  have m(i:Nat):v i∈c.s:=traceInside c ma i
  obtain ⟨_,nd,_⟩:=cycleTrace c ma
  have ne:v 1≠v 2:=fun e=>by have:=injectionRange nd (i:=1) (j:=2) (by omega) (by omega) e;omega
  obtain ⟨g⟩:=skipPair c big ma ch
  let d:Cycle G (n-2):=⟨g.s,g.nd,g.len,g.next,g.prev,g.inside,g.inv,g.diff,fun z m=>(g.edge _ m).2.2,g.cut⟩
  have sub(x:V)(qx:x∈d.s):x∈U ∧ x≠v 1 ∧ x≠v 2:=by
    have e:=List.mem_filter.mp (g.edge _ qx).1;exact ⟨p.mem_iff.mp e.1,of_decide_eq_true e.2⟩
  have o1:v 1∉d.s:=fun h=>(sub _ h).2.1 rfl
  have o2:v 2∉d.s:=fun h=>(sub _ h).2.2 rfl
  have nnd:(v 1::v 2::d.s).Nodup:=List.nodup_cons.mpr ⟨fun h=>(List.mem_cons.mp h).elim ne o1,List.nodup_cons.mpr ⟨o2,d.nd⟩⟩
  have size:U.length=n:=p.length_eq.symm.trans c.len
  have perm:=permSameLength nnd (b:=U) (by intro z h;rcases List.mem_cons.mp h with rfl|h;exact p.mem_iff.mp (m 1);rcases List.mem_cons.mp h with rfl|h;exact p.mem_iff.mp (m 2);exact (sub _ h).1) (by simp [d.len,size];omega)
  have rew:rimSum c (c.next a)=degOn G (v 1) U+degOn G (v 2) U:=by unfold rimSum;rw [degPerm G _ p,degPerm G _ p];rfl
  have lo:n-3≤degOn G (v 1) U+degOn G (v 2) U:=by have hz:=f.large;change n-3≤exteriorSum f at hz;omega
  apply fail;rw [rew];exact mx ⟨v 1,v 2,ne,c.edge _ (m 1),d,o1,o2,perm,lo⟩
theorem fourCap {G:Graph V}(sg:Simple G){n:Nat}{U:List V}(f:RimFrame G U n)(mx:IsMaximum f)(sm:exteriorSum f≤n-2)
    (c:Cycle G n)(p:c.s.Perm U)(big:7≤n)(no:¬Nonempty (Cycle G (n-1))){a:V}(ma:a∈c.s):
    rimSum c a+rimSum c (c.next (c.next a))≤2*n-2:=by
  let v:=iterateStep c.next a
  have m(i:Nat):v i∈c.s:=traceInside c ma i
  obtain ⟨ret,_,_⟩:=cycleTrace c ma
  have cap0:=hfsLemmaThreeBound sg c (by omega) no ma
  have cap2:=hfsLemmaThreeBound sg c (by omega) no (m 2)
  change rimSum c (v 0)+rimSum c (v 2)≤2*n-2
  change rimSum c (v 0)≤n at cap0
  by_cases high0:n≤rimSum c (v 0)
  · have ch:=((hfsLemmaThreeChords sg c big no ma).1 high0).2
    have imp:=chordCap f mx c p (by omega) (m 1) (show G (v 1) (iterateStep c.next (v 1) 3) from ch)
    change rimSum c (v 2)≤exteriorSum f at imp;omega
  by_cases high2:n≤rimSum c (v 2)
  · have ch:=((hfsLemmaThreeChords sg c big no (m 2)).1 high2).1
    have shift(i j:Nat):iterateStep c.next (v i) j=v (i+j):=iterateAdd ..
    rw [shift,show 2+(n-3)=n-1 by omega] at ch
    have three:iterateStep c.next (v (n-1)) 3=v 2:=by rw [shift,show n-1+3=n+2 by omega];exact congrArg (fun t=>c.next (c.next t)) ret
    have one:c.next (v (n-1))=v 0:=by change v (n-1+1)=v 0;rw [show n-1+1=n by omega];exact ret
    have imp:=chordCap f mx c p (by omega) (m (n-1)) (show G (v (n-1)) (iterateStep c.next (v (n-1)) 3) from three.symm ▸ sg.2 _ _ ch)
    rw [one] at imp;omega
  · omega
#print axioms chordCap
#print axioms fourCap
end A5.HFS

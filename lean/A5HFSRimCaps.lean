import A5HFSTrack
namespace A5.HFS
variable {V:Type} [DecidableEq V]
theorem retainEdge {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(f:RimFrame G U n)
    (ban:¬Nonempty (Cycle G (n-1))){x:V}(mx:x∈f.c.s):
    ∃h:Cycle G n,h.s.Perm U ∧ x∈h.s ∧ h.next x=f.c.next x:=by
  let c:=f.c;let L:=n-2
  obtain ⟨t,mt,ne,st⟩:=stitchAway sg big f ban x
  let v:=iterateStep c.next t
  have m(i:Nat):v i∈c.s:=traceInside c mt _
  obtain ⟨ret,nd,all⟩:=cycleTrace c mt
  obtain ⟨j,mj,vj⟩:=List.mem_map.mp ((all x).mp mx);have hj:j<L:=List.mem_range.mp mj
  have nz:j≠0:=by intro e;subst j;exact ne vj
  have same:U.length=n:=by have h:=f.part.length_eq;rw [List.length_cons,List.length_cons,f.c.len] at h;omega
  have inc(q:V)(qm:q∈c.s):q∈U:=f.part.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ qm))
  have aU:f.a∈U:=f.part.mem_iff.mp (by simp);have bU:f.b∈U:=f.part.mem_iff.mp (by simp)
  have ins (a b:V)(oa:a∉c.s)(ob:b∉c.s)(au:a∈U)(bu:b∈U)(ab:G a b)(at0:G a t)(bt:G b (c.next t)):
      ∃h:Cycle G n,h.s.Perm U ∧ x∈h.s ∧ h.next x=c.next x:=by
    let g(i:Nat):=if i=1 then a else if i=2 then b else v (if i=0 then 0 else i-2)
    let k(i:Nat):=if i=0 then 0 else i-2
    have bound(i:Nat)(h:i<n):k i<L:=by unfold k;dsimp [L];split <;> omega
    have neab:a≠b:=fun e=>sg.1 _ (e ▸ ab)
    have an(i:Nat):a≠v i:=fun e=>oa (e.symm ▸ m i);have bn(i:Nat):b≠v i:=fun e=>ob (e.symm ▸ m i)
    have retg:g n=g 0:=by simpa [g,show n≠0 by omega,show n≠1 by omega,show n≠2 by omega,v] using ret
    have inj(i s:Nat)(bi:i<n)(bs:s<n)(eq:g i=g s):i=s:=by
      change (if i=1 then a else if i=2 then b else v (k i))=(if s=1 then a else if s=2 then b else v (k s)) at eq
      by_cases i1:i=1 <;> by_cases i2:i=2 <;> by_cases s1:s=1 <;> by_cases s2:s=2 <;> simp [i1,i2,s1,s2,an,bn,fun h=>Ne.symm (an h),fun h=>Ne.symm (bn h),neab,Ne.symm neab] at eq ⊢ <;> first | omega | have z:=injectionRange nd (i:=k i) (j:=k s) (bound i bi) (bound s bs) eq;unfold k at z;split at z <;> split at z <;> omega
    have es(i:Nat)(bi:i<n):G (g i) (g (i+1)):=by
      by_cases z:i=0
      · subst i;simpa [g,v,iterateStep] using sg.2 _ _ at0
      by_cases one:i=1
      · subst i;simpa [g] using ab
      by_cases two:i=2
      · subst i;simpa [g,v,iterateStep] using bt
      · have h:=c.edge _ (m (i-2));change G (v (i-2)) (v (i-2+1)) at h
        simpa [g,z,one,two,show i+1≠1 by omega,show i+1≠2 by omega,show i+1-2=i-2+1 by omega] using h
    obtain ⟨h,ph,ep⟩:=trackedRun g (by omega) retg inj es
    have sub(q:V)(qm:q∈h.s):q∈U:=by
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp (ph.mem_iff.mp qm)
      unfold g;split;exact au;split;exact bu;exact inc _ (m _)
    have ex:g (j+2)=x:=by simpa [g,nz,show j+2≠1 by omega,show j+2≠2 by omega] using vj
    have ey:g (j+2+1)=c.next x:=by
      have eq:=congrArg c.next vj
      change v (j+1)=_ at eq
      simpa [g,show j+2+1≠1 by omega,show j+2+1≠2 by omega,show j+2+1-2=j+1 by omega] using eq
    have lt:j+2<n:=by dsimp [L] at hj;omega
    have mx':x∈h.s:=ph.mem_iff.mpr (List.mem_map.mpr ⟨j+2,List.mem_range.mpr lt,ex⟩)
    exact ⟨h,permSameLength h.nd sub (h.len.trans same.symm),mx',(congrArg h.next ex.symm).trans ((ep (j+2) lt).trans ey)⟩
  rcases st with ⟨a,b⟩|⟨b,a⟩
  · exact ins _ _ f.oa f.ob aU bU f.ab a b
  · exact ins _ _ f.ob f.oa bU aU (sg.2 _ _ f.ab) b a
theorem rimCap {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(f:RimFrame G U n)
    (ban:¬Nonempty (Cycle G (n-1))){x:V}(mx:x∈f.c.s):
      degOn G x U+degOn G (f.c.next x) U≤n:=by
  obtain ⟨c,p,mx,edge⟩:=retainEdge sg big f ban mx
  have cap:=hfsLemmaThreeBound sg c (by omega) ban mx
  simpa [rimSum,edge,degPerm G x p,degPerm G (f.c.next x) p] using cap
#print axioms rimCap
end A5.HFS

import A5HFSHighCase
namespace A5.HFS
variable {V:Type} [DecidableEq V]
noncomputable def exteriorSum {G:Graph V}{U:List V}{n:Nat}(f:RimFrame G U n):=degOn G f.a U+degOn G f.b U
def IsMaximum {G:Graph V}{U:List V}{n:Nat}(f:RimFrame G U n):Prop:=∀g:RimFrame G U n,exteriorSum g≤exteriorSum f
omit [DecidableEq V] in
theorem chooseMaximum {G:Graph V}{U:List V}{n:Nat}(initial:RimFrame G U n):∃f:RimFrame G U n,IsMaximum f:=by
  let P(s:Nat):Prop:=∃f:RimFrame G U n,exteriorSum f=s
  have bound(f:RimFrame G U n):exteriorSum f≤2*U.length:=by
    have a:degOn G f.a U≤U.length:=List.length_filter_le ..;have b:degOn G f.b U≤U.length:=List.length_filter_le ..;unfold exteriorSum;omega
  obtain ⟨s,_,⟨f,h⟩,mx⟩:=maxNatWitness (P:=P) (m:=2*U.length) ⟨_,bound initial,initial,rfl⟩
  exact ⟨f, fun g=>h ▸ mx _ (bound g) ⟨g,rfl⟩⟩
theorem rotatePair {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(f:RimFrame G U n)(big:15≤n)
    (mx:IsMaximum f) (t:V)(mt:t∈f.c.s)
    (ch:G f.a t ∧ G f.b (iterateStep f.c.next t 3) ∨ G f.b t ∧ G f.a (iterateStep f.c.next t 3)):
    degOn G (f.c.next t) U+degOn G (f.c.next (f.c.next t)) U≤exteriorSum f:=by
  classical
  let c:=f.c;let v:=iterateStep c.next t;let L:=n-2
  have m(i:Nat):v i∈c.s:=traceInside c mt i
  obtain ⟨ret,nd,_⟩:=cycleTrace c mt
  have inj(i j:Nat)(p:i<L)(q:j<L)(e:v i=v j):i=j:=injectionRange nd p q e
  have same:U.length=n:=by have h:=f.part.length_eq;rw [List.length_cons,List.length_cons,f.c.len] at h;omega
  have nu:U.Nodup:=f.part.nodup_iff.mp (List.nodup_cons.mpr ⟨fun mem=>(List.mem_cons.mp mem).elim f.ne f.oa,List.nodup_cons.mpr ⟨f.ob,c.nd⟩⟩)
  have inc(x:V)(xv:x∈c.s):x∈U:=f.part.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ xv))
  have one:v 1≠v 2:=fun e=>by have eq:=inj 1 2 (by dsimp [L];omega) (by dsimp [L];omega) e;omega
  change degOn G (v 1) U+degOn G (v 2) U≤exteriorSum f
  apply Classical.byContradiction;intro fail
  have score:n-3≤degOn G (v 1) U+degOn G (v 2) U:=by have low:=f.large;change n-3≤exteriorSum f at low;omega
  let W:=without U (v 1) (v 2)
  have build (a b:V)(ab:G a b)(au:a∈U)(bu:b∈U)(oa:a∉c.s)(ob:b∉c.s)(A:G a (v 0))(B:G b (v 3)):
      Nonempty (Cycle (OnSet G W) (n-2)):=by
    let g(i:Nat):=if i=1 then a else if i=2 then b else v i
    have ne:a≠b:=fun e=>sg.1 _ (e ▸ ab)
    have an(i:Nat):a≠v i:=fun e=>oa (e.symm ▸ m i)
    have bn(i:Nat):b≠v i:=fun e=>ob (e.symm ▸ m i)
    have fresh(i:Nat)(h:i<L):g i∈W:=by
      apply List.mem_filter.mpr
      by_cases u:i=1
      · simp [g,u,au,an]
      by_cases z:i=2
      · simp [g,u,z,bu,bn]
      · simp only [g,u,z,if_false,inc _ (m i),true_and,decide_eq_true_eq];exact ⟨fun e=>u (inj i 1 h (by dsimp [L];omega) e),fun e=>z (inj i 2 h (by dsimp [L];omega) e)⟩
    have back:g L=g 0:=by simpa [g,L,show n-2≠1 by omega,show n-2≠2 by omega,v] using ret
    apply fromRun g (by omega) back
    · intro i j p q e
      by_cases i1:i=1 <;> by_cases i2:i=2 <;> by_cases j1:j=1 <;> by_cases j2:j=2 <;> simp [g,i1,i2,j1,j2,an,bn,fun h=>Ne.symm (an h),fun h=>Ne.symm (bn h),ne,Ne.symm ne] at e ⊢ <;> first | omega | exact inj i j p q e
    · intro i h;refine ⟨fresh i h,?_,?_⟩
      · by_cases e:i+1=L
        · rw [e,back];exact fresh 0 (by dsimp [L];omega)
        · exact fresh (i+1) (by change i<L at h;omega)
      · by_cases i0:i=0
        · subst i;simpa [g] using sg.2 _ _ A
        by_cases i1:i=1
        · subst i;simpa [g] using ab
        by_cases i2:i=2
        · subst i;simpa [g] using B
        · simpa [g,i1,i2,show i+1≠1 by omega,show i+1≠2 by omega] using c.edge _ (m i)
  have ha:f.a∈U:=f.part.mem_iff.mp (by simp);have hb:f.b∈U:=f.part.mem_iff.mp (by simp)
  have rc:Nonempty (Cycle (OnSet G W) (n-2)):=ch.elim (fun ⟨a,b⟩=>build _ _ f.ab ha hb f.oa f.ob a b)
    (fun ⟨b,a⟩=>build _ _ (sg.2 _ _ f.ab) hb ha f.ob f.oa b a)
  obtain ⟨g⟩:=rc
  let d:Cycle G (n-2):=⟨g.s,g.nd,g.len,g.next,g.prev,g.inside,g.inv,g.diff,fun z m=>(g.edge _ m).2.2,g.cut⟩
  have sub(x:V)(m:x∈d.s):x∈U ∧ x≠v 1 ∧ x≠v 2:=by
    have e:=List.mem_filter.mp (g.edge x m).1;exact ⟨e.1,of_decide_eq_true e.2⟩
  have o1:v 1∉d.s:=fun h=>(sub _ h).2.1 rfl;have o2:v 2∉d.s:=fun h=>(sub _ h).2.2 rfl
  have nnd:(v 1::v 2::d.s).Nodup:=List.nodup_cons.mpr ⟨fun h=>(List.mem_cons.mp h).elim one o1,List.nodup_cons.mpr ⟨o2,d.nd⟩⟩
  have perm:=permSameLength nnd (b:=U) (by intro z h;rcases List.mem_cons.mp h with rfl|h;exact inc _ (m 1);rcases List.mem_cons.mp h with rfl|h;exact inc _ (m 2);exact (sub _ h).1) (by simp [d.len,same];omega)
  exact fail (mx ⟨v 1,v 2,one,c.edge _ (m 1),d,o1,o2,perm,score⟩)
#print axioms chooseMaximum
#print axioms rotatePair
end A5.HFS

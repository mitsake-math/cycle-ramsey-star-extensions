import A5HFSMaxPair
namespace A5.HFS
variable {V:Type} [DecidableEq V]
theorem trackedRun {G:Graph V}{n:Nat}(g:Nat→V)(big:3≤n)(ret:g n=g 0)
    (inj:∀i j,i<n → j<n → g i=g j → i=j)(es:∀i,i<n → G (g i) (g (i+1))):
    ∃c:Cycle G n, c.s.Perm ((List.range n).map g) ∧ ∀i,i<n → c.next (g i)=g (i+1):=by
  let D:Graph V:=fun x y=>∃i,i<n ∧ g i=x ∧ g (i+1)=y
  obtain ⟨c⟩:=fromRun (G:=D) g big ret inj (fun i h=>⟨i,h,rfl,rfl⟩)
  have sub(x:V)(m:x∈c.s):x∈(List.range n).map g:=by obtain ⟨i,lt,eq,_⟩:=c.edge x m;exact List.mem_map.mpr ⟨i,List.mem_range.mpr lt,eq⟩
  have p:=permSameLength c.nd sub (by simp [c.len])
  let d:Cycle G n:=⟨c.s,c.nd,c.len,c.next,c.prev,c.inside,c.inv,c.diff,by
    intro t m;obtain ⟨i,h,e,eq⟩:=c.edge t m;rw [←eq,←e];exact es i h,c.cut⟩
  refine ⟨d,p,?_⟩;intro i h
  have m:g i∈c.s:=p.mem_iff.mpr (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩)
  obtain ⟨j,lt,eq,s⟩:=c.edge (g i) m;have ji:=inj j i lt h eq;subst j;exact s.symm
private noncomputable def markCount {G:Graph V}{L:Nat}(c:Cycle G L)(a b:V)(t:V):Nat:=by classical exact if stitch c a b t then 1 else 0
theorem localGain {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(f:RimFrame G U n)
    (ban:¬Nonempty (Cycle G (n-1)))(t:V)(mt:t∈f.c.s):
    cycleWindow f.c.next (marks G f.a f.b) 3 t≤2+markCount f.c f.a f.b t+markCount f.c f.a f.b (f.c.next t):=by
  classical
  let c:=f.c;let x:=f.a;let y:=f.b
  obtain ⟨aa,bb,ab,ba,_⟩:=outsideRules sg big f ban
  have m1:=c.inside _ mt
  have h0:=aa t mt;have h1:=aa _ m1;have h2:=bb t mt;have h3:=bb _ m1
  have h4:=ab t mt;have h5:=ba t mt
  change _≤2+markCount c x y t+markCount c x y (c.next t)
  change G x t → ¬G x (c.next t) at h0
  change G x (c.next t) → ¬G x (c.next (c.next t)) at h1
  change G y t → ¬G y (c.next t) at h2
  change G y (c.next t) → ¬G y (c.next (c.next t)) at h3
  change G x t → ¬G y (c.next (c.next t)) at h4
  change G y t → ¬G x (c.next (c.next t)) at h5
  change cycleWindow c.next (marks G x y) 3 t≤_
  unfold markCount stitch; simp only [cycleWindow,marks,flagEdge]
  by_cases a0:G x t <;> by_cases a1:G x (c.next t) <;> by_cases a2:G x (c.next (c.next t)) <;>
    by_cases b0:G y t <;> by_cases b1:G y (c.next t) <;> by_cases b2:G y (c.next (c.next t)) <;> simp_all
theorem stitchAway {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(f:RimFrame G U n)
    (ban:¬Nonempty (Cycle G (n-1)))(z:V):∃t,t∈f.c.s ∧ t≠z ∧ stitch f.c f.a f.b t:=by
  classical
  let c:=f.c;let p:=markCount c f.a f.b
  have bound:3*(degOn G f.a c.s+degOn G f.b c.s)≤2*c.s.length+2*sumOn c.s p:=by
    have hh:sumOn c.s (cycleWindow c.next (marks G f.a f.b) 3)≤sumOn c.s (fun t=>2+p t+p (c.next t)):=by
      have gen(l:List V)(sub:l⊆c.s):sumOn l (cycleWindow c.next (marks G f.a f.b) 3)≤sumOn l (fun t=>2+p t+p (c.next t)):=by
        induction l with|nil=>exact Nat.le_refl _|cons a l ih=>exact Nat.add_le_add (localGain sg big f ban a (sub (List.mem_cons_self ..))) (ih (fun _ m=>sub (List.mem_cons_of_mem _ m)))
      exact gen _ (fun _ h=>h)
    rw [windowSum,marksSum,sumAdd,sumAdd,cycSumNext c p] at hh
    have ct:=sumConstantLe c.s (fun _=>2) 2 (fun _ _=>Nat.le_refl _);omega
  apply Classical.byContradiction;intro none
  have zero(t:V)(mt:t∈c.s)(ne:t≠z):p t=0:=by have h:¬stitch c f.a f.b t:=fun q=>none ⟨t,mt,ne,q⟩;simp [p,markCount,h]
  have cap:sumOn c.s p≤1:=by
    by_cases mz:z∈c.s
    · have perm:=List.perm_cons_erase mz;have eq:=sumPerm perm p
      have tail:=sumConstantLe (c.s.erase z) p 0 (fun t m=>by rw [zero t (List.mem_of_mem_erase m) (c.nd.mem_erase_iff.mp m).1];omega)
      have pz:p z≤1:=by unfold p markCount;split <;> decide
      change sumOn c.s p=p z+sumOn (c.s.erase z) p at eq;omega
    · have tail:=sumConstantLe c.s p 0 (fun t m=>by rw [zero t m (fun e=>mz (e ▸ m))];omega);omega
  rw [c.len] at bound;have h:=f.large;obtain ⟨da,db⟩:=rimDegree sg f
  change degOn G f.a U=1+degOn G f.a c.s at da;change degOn G f.b U=1+degOn G f.b c.s at db;omega
#print axioms trackedRun
#print axioms stitchAway
end A5.HFS

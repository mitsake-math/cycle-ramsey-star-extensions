import A5HFSFiveInput
namespace A5.HFS
variable {V:Type} [DecidableEq V]
structure RimFrame (G:Graph V)(U:List V)(n:Nat) where
  a:V
  b:V
  ne:a≠b
  ab:G a b
  c:Cycle G (n-2)
  oa:a∉c.s
  ob:b∉c.s
  part:(a::b::c.s).Perm U
  large:n-3≤degOn G a U+degOn G b U
theorem frameOfWitness {G:Graph V}{U:List V}(_nu:U.Nodup){n:Nat}(len:U.length=n)(big:2≤n)(w:TwoOutside G U n):Nonempty (RimFrame G U n):=by
  classical
  obtain ⟨a,b,ma,mb,ne,ab,large,⟨c⟩⟩:=w
  let d:Cycle G (n-2):=⟨c.s,c.nd,c.len,c.next,c.prev,c.inside,c.inv,c.diff,fun t m=>(c.edge _ m).2.2,c.cut⟩
  have incl(t:V)(mt:t∈d.s):t∈U ∧ t≠a ∧ t≠b:=by
    have z:=List.mem_filter.mp (c.edge t mt).1;exact ⟨z.1,of_decide_eq_true z.2⟩
  have oa:a∉d.s:=fun h=>(incl a h).2.1 rfl
  have ob:b∉d.s:=fun h=>(incl b h).2.2 rfl
  have nd:(a::b::d.s).Nodup:=List.nodup_cons.mpr ⟨fun m=>(List.mem_cons.mp m).elim ne oa,List.nodup_cons.mpr ⟨ob,d.nd⟩⟩
  have perm:=permSameLength nd (b:=U) (by intro t mt;rcases List.mem_cons.mp mt with rfl|m;exact ma;rcases List.mem_cons.mp m with rfl|m;exact mb;exact (incl _ m).1)
    (by simp [d.len,len];omega)
  exact ⟨⟨a,b,ne,ab,d,oa,ob,perm,large⟩⟩
noncomputable def holes {G:Graph V}{L:Nat}(c:Cycle G L)(x:V):Nat:=
  sumOn c.s (fun t=>if flagEdge G x t || flagEdge G x (c.next t) then 0 else 1)
theorem holeIdentity {G:Graph V}(sg:Simple G){L:Nat}(c:Cycle G L)(big:3≤L)(ban:¬Nonempty (Cycle G (L+1)))
    {x:V}(off:x∉c.s):holes c x+2*degOn G x c.s=L:=by
  classical
  let A(t:V):=val G x t
  let e(t:V):=if flagEdge G x t || flagEdge G x (c.next t) then 0 else 1
  have localEq(t:V)(m:t∈c.s):e t+A t+A (c.next t)=1:=by
    have con:=noConsecutiveExternal sg c big ban off m
    by_cases q:G x t <;> by_cases z:G x (c.next t) <;> simp_all [e,A,val,flagEdge]
  have sum:=sumCong c.s localEq
  have const (l:List V):sumOn l (fun _=>1)=l.length:=by
    induction l with|nil=>rfl|cons a l ih=>change 1+sumOn l _=l.length+1;omega
  rw [sumAdd,sumAdd,cycSumNext c A,const,c.len] at sum
  have w:sumOn c.s A=degOn G x c.s:=sumMark G x c.s
  change sumOn c.s e+2*degOn G x c.s=L;omega
theorem outsideRules {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(f:RimFrame G U n)
    (ban:¬Nonempty (Cycle G (n-1))):
    let c:=f.c
    (∀t,t∈c.s → G f.a t → ¬G f.a (c.next t)) ∧
    (∀t,t∈c.s → G f.b t → ¬G f.b (c.next t)) ∧
    (∀t,t∈c.s → G f.a t → ¬G f.b (c.next (c.next t))) ∧
    (∀t,t∈c.s → G f.b t → ¬G f.a (c.next (c.next t))) ∧
    holes c f.a+holes c f.b≤6:=by
  classical
  let c:=f.c
  have no:¬Nonempty (Cycle G ((n-2)+1)):=by rwa [show n-2+1=n-1 by omega]
  have cross (a b:V)(oa:a∉c.s)(ob:b∉c.s)(edge:G a b)(t:V)(mt:t∈c.s)(atv:G a t)(bt:G b (c.next (c.next t))):False:=by
    have ne:a≠b:=fun e=>sg.1 _ (e ▸ edge)
    have zz:=replaceArc c mt (d:=2) (by omega) (by omega) [a,b] (by simp [ne])
      (by intro z m;simp at m;rcases m with rfl|rfl;exact oa;exact ob)
      (show Chain G t [a,b] (c.next (c.next t)) from ⟨sg.2 _ _ atv,edge,bt⟩) (by simp <;> omega)
    exact ban (by simpa [show n-2-2+1+2=n-1 by omega] using zz)
  refine ⟨fun _ m=>noConsecutiveExternal sg c (by omega) no f.oa m,fun _ m=>noConsecutiveExternal sg c (by omega) no f.ob m,
    cross _ _ f.oa f.ob f.ab,cross _ _ f.ob f.oa (sg.2 _ _ f.ab),?_⟩
  have da:=degPerm G f.a f.part;have db:=degPerm G f.b f.part
  rw [degCons,degCons] at da db
  have ga:G f.a f.b:=f.ab;have gb:G f.b f.a:=sg.2 _ _ ga
  simp [flagEdge,sg.1,ga,gb] at da db
  have al:=holeIdentity sg c (by omega) no f.oa;have bl:=holeIdentity sg c (by omega) no f.ob
  have h:=f.large;change holes c f.a+holes c f.b≤6;change 1+degOn G f.a c.s=degOn G f.a U at da
  change 1+degOn G f.b c.s=degOn G f.b U at db;omega
#print axioms outsideRules
end A5.HFS

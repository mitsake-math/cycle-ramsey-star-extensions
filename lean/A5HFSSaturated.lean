import A5HFSStitch
namespace A5.HFS
variable {V:Type} [DecidableEq V]
theorem successorsApart {R : Graph V} (sr : Simple R) {n : Nat} (c : Cycle R n)
    (len : 3≤n) (no1 : ¬Nonempty (Cycle R (n+1)))
    {x a b : V} (off : x∉c.s) (ha : a∈c.s) (hb : b∈c.s) (ab : a≠b)
    (xa : R x a) (xb : R x b) :
    ¬R (c.next a) (c.next b) := by
  let f := iterateStep c.next a
  obtain ⟨ret,_,enum⟩ := cycleTrace c ha
  obtain ⟨j,mj,fj⟩ := List.mem_map.mp ((enum b).mp hb)
  have lt := List.mem_range.mp mj
  have lo : 2≤j := by
    cases j with
    | zero => exact False.elim (ab fj)
    | succ i => cases i with
      | zero => exact False.elim (noConsecutiveExternal sr c len no1 off ha xa (show R x (iterateStep c.next a 1) by rw [fj]; exact xb))
      | succ i => omega
  have hi : j+1<n := by
    by_cases en : j+1=n
    · have endret : f n=a := ret
      have nb : c.next b=a := by rw [← fj]; exact (show f (j+1) = a from en ▸ endret)
      exact False.elim (noConsecutiveExternal sr c len no1 off hb xb (nb ▸ xa))
    omega
  have head : Chain R a [x] (f j) := ⟨sr.2 _ _ xa,(by change R x (iterateStep c.next a j); rw [fj]; exact xb)⟩
  have succEq : f (j+1)=c.next b := congrArg c.next fj
  intro e
  have z := twoCut sr c ha lo hi [x] [] (by simp)
      (by intro v mv; simp at mv; exact mv ▸ off) head (by change R (c.next a) (f (j+1)); rw [succEq]; exact e)
  exact no1 (by simpa using z)
def isHole {G:Graph V}{L:Nat}(c:Cycle G L)(x t:V):Prop:=¬G x t ∧ ¬G x (c.next t)
omit [DecidableEq V] in
theorem termLe (l:List V)(f:V→Nat){t:V}(m:t∈l):f t≤sumOn l f:=by
  induction l with
  | nil=>simp at m
  | cons a l ih=>
    change _≤f a+sumOn l f
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · have h:=ih m;omega
omit [DecidableEq V] in
theorem holePositive {G:Graph V}{L:Nat}(c:Cycle G L){x t:V}(mt:t∈c.s)(ho:isHole c x t):
    1≤holes c x:=by
  classical
  have h:=termLe c.s (fun r=>if flagEdge G x r || flagEdge G x (c.next r) then 0 else 1) mt
  simpa [holes,flagEdge,ho.1,ho.2] using h
theorem phase {G:Graph V}(sg:Simple G){L:Nat}(c:Cycle G L)(big:3≤L)(ban:¬Nonempty (Cycle G (L+1)))
    {x:V}(off:x∉c.s)(none:holes c x=0){t:V}(mt:t∈c.s):G x (c.next t) ↔ ¬G x t:=by
  have ind:=noConsecutiveExternal sg c big ban off mt
  refine ⟨fun e h=>ind h e,fun no=>?_⟩;apply Classical.byContradiction;intro nope;have h:=holePositive c mt (x:=x) ⟨no,nope⟩;omega
theorem bothSaturated {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)
    (supp:∀x y,G x y → x∈U ∧ y∈U)(f:RimFrame G U n)
    (ban:¬Nonempty (Cycle G (n-1)))(top:n≤degOn G f.a U+degOn G f.b U):BipartiteOn G:=by
  classical
  let c:=f.c;let a:=f.a;let b:=f.b
  have no:¬Nonempty (Cycle G ((n-2)+1)):=by rwa [show n-2+1=n-1 by omega]
  obtain ⟨da,db⟩:=rimDegree sg f
  have ha:=holeIdentity sg c (by omega) no f.oa;have hb:=holeIdentity sg c (by omega) no f.ob
  change degOn G f.a U=1+degOn G f.a c.s at da;change degOn G f.b U=1+degOn G f.b c.s at db
  have za:holes c a=0:=by change holes c f.a=0;omega
  have zb:holes c b=0:=by change holes c f.b=0;omega
  have pa (x:V)(m:x∈c.s):G a (c.next x) ↔ ¬G a x:=phase sg c (by omega) no f.oa za m
  have pb (x:V)(m:x∈c.s):G b (c.next x) ↔ ¬G b x:=phase sg c (by omega) no f.ob zb m
  obtain ⟨_,_,cross,_,_⟩:=outsideRules sg big f ban
  have dis(x:V)(m:x∈c.s)(ax:G a x)(bx:G b x):False:=by
    have bn:=pb _ (c.inside _ m);exact cross _ m ax (bn.mpr (fun q=>(pb x m).mp q bx))
  have color(x:V)(m:x∈c.s):G b x ↔ ¬G a x:=by
    refine ⟨fun bx ax=>dis _ m ax bx,fun na=>?_⟩;apply Classical.byContradiction;intro nb
    exact dis _ (c.inside _ m) ((pa x m).mpr na) ((pb x m).mpr nb)
  have cut(x y:V)(mx:x∈c.s)(my:y∈c.s)(ed:G x y):¬ (G a x ↔ G a y):=by
    intro eq;let u:=c.prev x;let v:=c.prev y
    have ⟨mu,su⟩:=cyclePrev c x mx;have ⟨mv,sv⟩:=cyclePrev c y my
    have ne:u≠v:=by
      intro e;have xy:x=y:=su.symm.trans ((congrArg c.next e).trans sv);exact sg.1 y (xy ▸ ed)
    have edge:G (c.next u) (c.next v):=by simpa only [su,sv,u,v] using ed
    by_cases ax:G a x
    · have ay:=eq.mp ax
      have au:¬G a u:=(pa u mu).mp (su.symm ▸ ax);have av:¬G a v:=(pa v mv).mp (sv.symm ▸ ay)
      exact successorsApart sg c (by omega) no f.ob mu mv ne ((color u mu).mpr au) ((color v mv).mpr av) edge
    · have ay:¬G a y:=fun ay=>ax (eq.mpr ay)
      have au:G a u:=Classical.byContradiction (fun h=>ax (su ▸ (pa u mu).mpr h))
      have av:G a v:=Classical.byContradiction (fun h=>ay (sv ▸ (pa v mv).mpr h))
      exact successorsApart sg c (by omega) no f.oa mu mv ne au av edge
  let col(x:V):Bool:=if x=a then false else if x=b then true else flagEdge G a x
  have ab:a≠b:=f.ne
  have ca:col a=false:=by simp [col]
  have cb:col b=true:=by simp [col,Ne.symm ab]
  have cr(x:V)(m:x∈c.s):col x=flagEdge G a x:=by
    have oa:a∉c.s:=f.oa;have ob:b∉c.s:=f.ob
    have xa:x≠a:=fun e=>oa (e ▸ m);have xb:x≠b:=fun e=>ob (e ▸ m);simp [col,xa,xb]
  have casesU(x:V)(m:x∈U):x=a ∨ x=b ∨ x∈c.s:=by simpa only [List.mem_cons] using f.part.mem_iff.mpr m
  refine ⟨col,?_⟩;intro x y ed
  obtain ⟨mx,my⟩:=supp _ _ ed
  rcases casesU x mx with rfl|rfl|xi <;> rcases casesU y my with rfl|rfl|yi
  · exact (sg.1 _ ed).elim
  · simp [ca,cb]
  · simp [ca,cr _ yi,flagEdge,ed]
  · simp [ca,cb]
  · exact (sg.1 _ ed).elim
  · simp [cb,cr _ yi,flagEdge,(color _ yi).mp ed]
  · simp [ca,cr _ xi,flagEdge,sg.2 _ _ ed]
  · simp [cb,cr _ xi,flagEdge,(color _ xi).mp (sg.2 _ _ ed)]
  · rw [cr _ xi,cr _ yi];simp [flagEdge];exact cut _ _ xi yi ed
#print axioms bothSaturated
end A5.HFS

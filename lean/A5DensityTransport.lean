import A5NonCircular
namespace A5
variable {V W : Type}

theorem countEdgeMap {G : Graph V} {D : Graph W} (f : V→W) (iff : ∀a b,D (f a) (f b) ↔ G a b)
    (u : List V) : edgeCount D (u.map f)=edgeCount G u := by
  classical
  have flags (a b : V) : flagEdge D (f a) (f b)=flagEdge G a b := by simp only [flagEdge,decide_eq_decide];exact iff _ _
  have deg (a : V) (l : List V) : degOn D (f a) (l.map f)=degOn G a l := by
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.map_cons,degCons,flags,ih]
  induction u with
  | nil => rfl
  | cons a u ih => change degOn D (f a) (u.map f)+edgeCount D (u.map f)=degOn G a u+edgeCount G u;rw [deg,ih]

theorem mapCycleOnSupport {G : Graph V} {D : Graph W} {n : Nat} (c : Cycle G n) (big : 3≤n)
    (f : V→W) (inj : ∀x,x∈c.s → ∀y,y∈c.s → f x=f y → x=y)
    (edges : ∀x,x∈c.s → D (f x) (f (c.next x))) : Nonempty (Cycle D n) := by
  classical
  obtain ⟨a,ma⟩:=List.exists_mem_of_length_pos (l:=c.s) (by rw [c.len];omega)
  let h:=iterateStep c.next a
  obtain ⟨ret,nn,_⟩:=cycleTrace c ma
  exact fromRun (fun i => f (h i)) big (congrArg f ret)
    (fun i j hi hj e => injectionRange nn hi hj (inj _ (traceInside c ma i) _ (traceInside c ma j) e))
    (fun i _ => edges _ (traceInside c ma i))

/-- Brandt's statement on a host transfers to *any embedded vertex type*.
Consequently no uniform hypothesis over all Lean types is necessary. -/
theorem brandtPullback (f : W→V) (inj : ∀x y,f x=f y → x=y) (br : BrandtInput V) : BrandtInput W := by
  intro G u sg nd six nonbi dense L d cyc hd le
  classical
  let D (a b : V) := ∃x y,f x=a ∧ f y=b ∧ G x y
  have iff (x y : W) : D (f x) (f y) ↔ G x y := by
    constructor
    · rintro ⟨a,b,ea,eb,g⟩;rwa [inj _ _ ea,inj _ _ eb] at g
    · exact fun e=>⟨x,y,rfl,rfl,e⟩
  have sd : Simple D := by
    refine ⟨?_,?_⟩
    · rintro a ⟨x,y,ex,ey,g⟩;exact sg.1 _ ((inj x y (ex.trans ey.symm))▸g)
    · rintro a b ⟨x,y,ex,ey,g⟩;exact ⟨y,x,ey,ex,sg.2 _ _ g⟩
  have inside (x : W) (mx:x∈u) : f x∈u.map f := List.mem_map.mpr ⟨x,mx,rfl⟩
  have good (x y : W) (e : OnSet G u x y) : OnSet D (u.map f) (f x) (f y) :=
    ⟨inside _ e.1,inside _ e.2.1,(iff _ _).mpr e.2.2⟩
  have nbi : ¬BipartiteOn (OnSet D (u.map f)) := by
    rintro ⟨b,sep⟩;exact nonbi ⟨fun t=>b (f t),fun x y e=>sep _ _ (good x y e)⟩
  have dl : Nonempty (Cycle (OnSet D (u.map f)) L) := cyc.elim (fun c=>mapSimpleCycle f inj good (by omega) c)
  obtain ⟨c⟩ := br D (u.map f) sd (mapDistinct inj nd) (by simpa using six) nbi
    (by simpa only [List.length_map,countEdgeMap f iff] using dense) L d dl hd le
  obtain ⟨z,_⟩:=List.exists_mem_of_length_pos (l:=u) (by omega)
  let back (t : V) := if h : ∃w,f w=t then Classical.choose h else z
  have inverse (i : W) : back (f i)=i := by
    have h : ∃w,f w=f i:=⟨i,rfl⟩
    simpa only [back,dif_pos h] using inj _ _ (Classical.choose_spec h)
  have fib (t : V) (m:t∈u.map f) : f (back t)=t ∧ back t∈u := by
    obtain ⟨w,mw,rfl⟩:=List.mem_map.mp m;rw [inverse];exact ⟨rfl,mw⟩
  apply mapCycleOnSupport c hd back
  · intro a ma b mb eq
    exact (fib a (c.edge a ma).1).1.symm.trans ((congrArg f eq).trans (fib b (c.edge b mb).1).1)
  · intro a ma
    have e:=c.edge a ma;have ha:=fib a e.1;have hb:=fib _ e.2.1
    refine ⟨ha.2,hb.2,(iff _ _).mp ?_⟩
    rw [ha.1,hb.1];exact e.2.2
#print axioms brandtPullback
end A5

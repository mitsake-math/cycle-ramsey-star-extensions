import A5CliqueDetour
namespace A5
variable {V : Type} [DecidableEq V]

theorem rimOre {B : Graph V} (sb : Simple B) {n : Nat} (c : Cycle B n) (big : 3≤n)
    (maxi : MaxCycleAt B n) {a x : V} (ma:a∈c.s) (ox:x∉c.s) (xb:B x (c.next a)) :
    degOn B a c.s+degOn B x c.s≤n := by
  let b:=c.next a
  let f:=iterateStep c.next b
  obtain ⟨ret,nn,_⟩:=cycleTrace c (c.inside a ma)
  have mem (i : Nat) : f i∈c.s := traceInside c (c.inside a ma) i
  have last : f (n-1)=a := by
    have h : c.next (f (n-1))=b := by
      change f (n-1+1)=b;rw [show n-1+1=n by omega];exact ret
    exact (c.inv _ (mem _)).symm.trans ((congrArg c.prev h).trans (c.inv _ ma))
  let p : RootPath B (x::c.s) x n := {
    f := fun i => if i=0 then x else f (i-1)
    first := by simp
    inside := by
      intro i hi;split <;> first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ (mem _)
    unique := by
      intro i j hi hj eq;split at eq <;> split at eq
      · omega
      · exact (ox (eq.symm▸mem _)).elim
      · exact (ox (eq▸mem _)).elim
      · have := injectionRange nn (i:=i-1) (j:=j-1) (by omega) (by omega) eq;omega
    edges := by
      intro i hi;by_cases eq : i=0
      · subst i;exact xb
      · simp only [if_neg eq,if_neg (show i+1≠0 by omega),Nat.add_sub_cancel]
        have h:=c.edge _ (mem (i-1))
        change B (f (i-1)) (f (i-1+1)) at h
        rwa [show i-1+1=i by omega] at h }
  have p0 : p.f 0=x := p.first
  have pn : p.f n=a := by simpa [p,show n≠0 by omega] using last
  apply Nat.le_of_not_gt;intro gt
  have sum : (x::c.s).length≤degOn B (p.f 0) (x::c.s)+degOn B (p.f n) (x::c.s) := by
    rw [p0,pn,degCons,degCons,List.length_cons,c.len];omega
  rcases oreCycleFromPath sb (List.nodup_cons.mpr ⟨ox,c.nd⟩) p (by omega) sum with w|w
  · obtain ⟨z⟩:=w;exact maxi (n+1) (by omega) (weakenCycle z (fun _ _ h => h.2.2))
  · obtain ⟨z⟩:=w;exact maxi (n+2) (by omega) (weakenCycle z (fun _ _ h => h.2.2))

theorem noConsecutiveActive {H : Host V} {G : Graph V} {k : Nat} (c : Cycle G (2*k))
    (sg : Simple G) (hk : 3≤k) (sz : H.all.length=3*k+1) (maxi : MaxCycleAt G (2*k))
    (high : ∀x y,G x y → H.all.length≤degOn G x H.all+degOn G y H.all+1)
    (f : RimOutside H c) (empty : ∀x,x∈f.X → ∀y,y∈f.X → ¬G x y)
    {a x y : V} (ma:a∈c.s) (mx:x∈f.X) (my:y∈f.X) (xa:G x a) (yb:G y (c.next a)) : False := by
  let b:=c.next a
  have mb:=c.inside a ma
  have ox:=(f.outside x).mp mx;have oy:=(f.outside y).mp my
  have first:=rimOre sg c (by omega) maxi ma oy yb
  have mc : b∈(reverseCycle sg c).s :=mb
  have eq : (reverseCycle sg c).next b=a :=c.inv _ ma
  have maxi' : MaxCycleAt G (2*k) :=maxi
  have second:=rimOre sg (reverseCycle sg c) (by omega) maxi' mc ox (eq.symm▸xa)
  change degOn G b c.s+degOn G x c.s≤2*k at second
  have de (i : V) : degOn G i H.all=degOn G i c.s+degOn G i f.X := (degPerm G i f.perm).symm.trans (degreeAppend ..)
  have zero (v : V) (mv:v∈f.X) : degOn G v f.X=0 := by
    apply List.length_eq_zero_iff.mpr;apply List.filter_eq_nil_iff.mpr
    intro u mu;simpa [flagEdge] using empty v mv u mu
  have cap := degreeNoCommon G a b f.nd (fun v mv av bv => noConsecutiveExternal sg c (by omega) (maxi _ (by omega))
    ((f.outside _).mp mv) ma (sg.2 _ _ av) (sg.2 _ _ bv))
  have h:=high x a xa;have h':=high y b yb
  rw [de x,de a,zero _ mx,sz] at h
  rw [de y,de b,zero _ my,sz] at h'
  rw [f.len] at cap;omega
#print axioms noConsecutiveActive
end A5


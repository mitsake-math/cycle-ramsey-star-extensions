import A5ExteriorBounds
namespace A5
variable {V : Type} [DecidableEq V]

theorem degreeAvoidList (G : Graph V) (x : V) {U E : List V} (nu : U.Nodup)
    (ne : E.Nodup) (sub : E⊆U) (avoid : ∀v,v∈E → ¬G x v) :
    degOn G x U+E.length≤U.length := by
  let A := U.filter (flagEdge G x)
  have d : (A++E).Nodup := List.pairwise_append.mpr ⟨nu.filter _,ne,by
    intro a ma b mb eq;subst b;exact avoid a mb ((flagEdge_iff ..).mp (List.mem_filter.mp ma).2)⟩
  have s : A++E⊆U := by
    intro a m;rcases List.mem_append.mp m with h|h;exact (List.mem_filter.mp h).1;exact sub h
  simpa [A,degOn] using size_le d s

theorem degreeNoCommon (G : Graph V) (x y : V) {U : List V} (nu : U.Nodup)
    (apart : ∀v,v∈U → G x v → ¬G y v) : degOn G x U+degOn G y U≤U.length := by
  apply degreeAvoidList G x nu (nu.filter _) (fun _ m => (List.mem_filter.mp m).1)
  intro a ma xa;exact apart a (List.mem_filter.mp ma).1 xa ((flagEdge_iff ..).mp (List.mem_filter.mp ma).2)

structure RimOutside (H : Host V) {B : Graph V} {k : Nat} (c : Cycle B (2*k)) where
  X : List V
  nd : X.Nodup
  len : X.length=k+1
  outside : ∀v,v∈X ↔ v∉c.s
  perm : (c.s++X).Perm H.all

theorem makeRimOutside (H : Host V) {B : Graph V} {k : Nat} (c : Cycle B (2*k))
    (sz : H.all.length=3*k+1) : Nonempty (RimOutside H c) := by
  obtain ⟨X,nx,lx,off⟩:=outside H c.nd
  have len := c.len
  refine ⟨⟨X,nx,by omega,off,permSameLength ?_ (fun _ _ => H.full _) ?_⟩⟩
  · exact List.pairwise_append.mpr ⟨c.nd,nx,fun x mx y my eq => (off y).mp my (eq▸mx)⟩
  · simp;omega

theorem exteriorUniversal {H : Host V} {B : Graph V} {k : Nat} (c : Cycle B (2*k))
    (sb : Simple B) (hk : 3≤k) (sz : H.all.length=3*k+1) (maxi : MaxCycleAt B (2*k))
    (high : ∀x y,B x y → H.all.length≤degOn B x H.all+degOn B y H.all+1)
    (f : RimOutside H c) {x y : V} (mx : x∈f.X) (my : y∈f.X) (xy : B x y) :
    ∀u,u∈f.X → x≠u → B x u := by
  have ox := (f.outside x).mp mx;have oy := (f.outside y).mp my
  have xne : x≠y := by rintro rfl;exact sb.1 _ xy
  have de (i : V) : degOn B i H.all=degOn B i c.s+degOn B i f.X :=
    (degPerm B i f.perm).symm.trans (degreeAppend ..)
  have sum:=high x y xy
  rw [de x,de y,sz] at sum
  have size:=f.len
  have cp : degOn B y f.X+1≤f.X.length := by
    simpa using degreeAvoidList B y f.nd (E:=[y]) (by simp) (by simpa using my)
      (by intro a h;simp at h;subst a;exact sb.1 _)
  by_cases common : ∃z,z∈f.X ∧ B x z ∧ B y z
  · obtain ⟨z,mz,xz,yz⟩:=common
    have rim:=rimBoundCommon sb c (by omega) maxi ox oy ((f.outside _).mp mz) xne xz (sb.2 _ _ yz)
    intro u mu ne;apply Classical.byContradiction;intro no
    have lack := degreeAvoidList B x f.nd (E:=[x,u]) (by simp [ne])
      (by intro a m;simp at m;rcases m with rfl|rfl <;> assumption)
      (by intro a h;simp at h;rcases h with rfl|rfl;exact sb.1 _;exact no)
    simp at lack;omega
  · have lim:=degreeNoCommon B x y f.nd (fun v mv xv yv => common ⟨v,mv,xv,yv⟩)
    have rim:=rimBoundEdge sb c (by omega) maxi ox oy xy
    omega

theorem exteriorDichotomy {H : Host V} {B : Graph V} {k : Nat} (c : Cycle B (2*k))
    (sb : Simple B) (hk : 3≤k) (sz : H.all.length=3*k+1) (maxi : MaxCycleAt B (2*k))
    (high : ∀x y,B x y → H.all.length≤degOn B x H.all+degOn B y H.all+1)
    (f : RimOutside H c) :
    (∀x,x∈f.X → ∀y,y∈f.X → ¬B x y) ∨ (∀x,x∈f.X → ∀y,y∈f.X → x≠y → B x y) := by
  by_cases hit : ∃a,a∈f.X ∧ ∃b,b∈f.X ∧ B a b
  · obtain ⟨a,ma,b,mb,ab⟩:=hit
    have allA:=exteriorUniversal c sb hk sz maxi high f ma mb ab
    refine .inr ?_;intro x mx y my ne
    by_cases e : x=a
    · subst x;exact allA y my ne
    · exact exteriorUniversal c sb hk sz maxi high f mx ma (sb.2 _ _ (allA x mx (Ne.symm e))) y my ne
  · exact .inl (fun x mx y my e => hit ⟨x,mx,y,my,e⟩)
#print axioms exteriorDichotomy
end A5


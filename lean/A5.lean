import Std

/-!
Star extensions of cycle Ramsey colourings with prescribed wild edges.
Lean 4.19.0, standard library only. Run lean A5.lean
Edges are undirected, by using their symmetric closure when needed.
A component representative set is a list of vertices distinguished by
an edge-invariant labelling. Equivalently it meets each component at most
once: a label is constant along every walk, and component identifiers
themselves are admissible labels. Thus Wide G t means c(G) ≥ t.
-/
namespace A5
variable {V : Type} [DecidableEq V]
abbrev Graph (V : Type) := V → V → Prop
def Pair (a b x y : V) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)
def dropEdge (G : Graph V) (a b : V) : Graph V :=
  fun x y => G x y ∧ ¬ Pair a b x y
def Invariant (G : Graph V) (f : V → V) := ∀ x y, G x y → f x = f y
def Sep (f : V → V) (u : List V) :=
  ∀ x, x ∈ u → ∀ y, y ∈ u → f x = f y → x = y
def Wide (G : Graph V) (t : Nat) :=
  ∃ (f : V → V) (u : List V), Invariant G f ∧ u.Nodup ∧ Sep f u ∧ t ≤ u.length
def Bridge (G : Graph V) (a b : V) :=
  G a b ∧ ∃ f : V → V, Invariant (dropEdge G a b) f ∧ f a ≠ f b
def HasBridge (G : Graph V) := ∃ a b, Bridge G a b
def RankTest (G : Graph V) (q : Nat) :=
  Wide G (q+1) ∨ (Wide G q ∧ ¬ Wide G (q+1) ∧ HasBridge G)
-- In RankTest the parameter q is N-k, one less than the paper's q.
def Relaxed (G : Graph V) (q : Nat) :=
  Wide G (q+1) ∨ ∃ a b, G a b ∧ Wide (dropEdge G a b) (q+1)

theorem size_le {u w : List V} (nd : u.Nodup) (sub : u ⊆ w) :
    u.length ≤ w.length := by
  induction u generalizing w with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp nd
    have h := sub (List.mem_cons_self ..)
    have hh := ih hn (w := w.erase x) (by
      intro y hy
      have yn : y ≠ x := by rintro rfl; exact hx hy
      exact (List.mem_erase_of_ne yn).mpr (sub (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem h] at hh
    have := List.length_pos_of_mem h
    simp only [List.length_cons]
    omega

omit [DecidableEq V] in
theorem cutLength (u : List V) (p : V → Bool) :
    (u.filter p).length + (u.filter fun x => !(p x)).length = u.length := by
  induction u with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [List.filter_cons,h] <;> omega

theorem injection {u w : List V} (nd : u.Nodup) (f : V → V)
    (inj : Sep f u) (into : ∀ x, x ∈ u → f x ∈ w) : u.length ≤ w.length := by
  have hn : (u.map f).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp_of_mem (fun hx hy ne eq => ne (inj _ hx _ hy eq)) nd)
  rw [← List.length_map (f := f)]
  apply size_le hn
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact into x hx

theorem separate {f : V → V} {u : List V} (hn : u.Nodup) (hs : Sep f u)
    (a : V) : ∃ w : List V, w.Nodup ∧ Sep f w ∧ u.length ≤ w.length ∧
      a ∈ w ∧ ∀ x, x ∈ u → f x ≠ f a → x ∈ w := by
  by_cases h : ∃ z, z ∈ u ∧ f z = f a
  · obtain ⟨z,hz,he⟩ := h
    have dif : ∀ x, x ∈ u.erase z → f x ≠ f a := by
      intro x hx heq
      have hxz := hs x (List.mem_of_mem_erase hx) z hz (heq.trans he.symm)
      exact hn.not_mem_erase (hxz ▸ hx)
    refine ⟨a :: u.erase z, List.nodup_cons.mpr ⟨fun ha => dif a ha rfl, hn.erase _⟩,
      ?_, ?_, List.mem_cons_self .., ?_⟩
    · intro x hx y hy eq
      rcases List.mem_cons.mp hx with rfl|hx1 <;> rcases List.mem_cons.mp hy with rfl|hy1
      · rfl
      · exact False.elim (dif _ hy1 eq.symm)
      · exact False.elim (dif _ hx1 eq)
      · exact hs _ (List.mem_of_mem_erase hx1) _ (List.mem_of_mem_erase hy1) eq
    · rw [List.length_cons, List.length_erase_of_mem hz]; omega
    · intro x hx ne
      exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne (by rintro rfl; exact ne he)).mpr hx)
  · have dif : ∀ x, x ∈ u → f x ≠ f a := fun x hx he => h ⟨x,hx,he⟩
    refine ⟨a :: u, List.nodup_cons.mpr ⟨fun ha => dif a ha rfl, hn⟩,
      ?_, by simp, List.mem_cons_self .., fun _ hx _ => List.mem_cons_of_mem _ hx⟩
    intro x hx y hy eq
    rcases List.mem_cons.mp hx with rfl|hx1 <;> rcases List.mem_cons.mp hy with rfl|hy1
    · rfl
    · exact False.elim (dif _ hy1 eq.symm)
    · exact False.elim (dif _ hx1 eq)
    · exact hs _ hx1 _ hy1 eq

theorem lostAtMostOne {G : Graph V} {a b : V} {q : Nat}
    (h : Wide (dropEdge G a b) (q+1)) : Wide G q := by
  obtain ⟨f,u,hf,hn,hs,hl⟩ := h
  obtain ⟨w,nd,sep,len,ha,_⟩ := separate hn hs a
  let g := fun x => if f x = f a then f b else f x
  refine ⟨g,w.erase a,?_,nd.erase _,?_,by rw [List.length_erase_of_mem ha]; omega⟩
  · intro x y e
    by_cases p : Pair a b x y
    · rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [g]
    · simp only [g,hf x y ⟨e,p⟩]
  · have same : ∀ x, x ∈ w.erase a → g x = f x := by
      intro x hx
      exact if_neg (fun eq => nd.not_mem_erase
        ((sep x (List.mem_of_mem_erase hx) a ha eq) ▸ hx))
    intro x hx y hy eq
    rw [same x hx,same y hy] at eq
    exact sep _ (List.mem_of_mem_erase hx) _ (List.mem_of_mem_erase hy) eq

theorem gainOne {G : Graph V} {a b : V} {q : Nat}
    (br : Bridge G a b) (h : Wide G q) : Wide (dropEdge G a b) (q+1) := by
  classical
  obtain ⟨e,g,hg,dif⟩ := br
  obtain ⟨f,u,hf,hn,hs,hl⟩ := h
  obtain ⟨w,nd,sep,len,ha,_⟩ := separate hn hs a
  have eq := hf a b e
  have ne : a ≠ b := fun he => dif (congrArg g he)
  have nb : b ∉ w := fun hb => ne (sep a ha b hb eq)
  -- Normalize labels on the old representatives, then split off b's side.
  let norm := fun z => if h : ∃ x, x ∈ w ∧ f x = z then Classical.choose h else a
  have fix : ∀ x, x ∈ w → norm (f x) = x := by
    intro x hx
    have h : ∃ y, y ∈ w ∧ f y = f x := ⟨x,hx,rfl⟩
    simp only [norm,dif_pos h]
    exact sep _ (Classical.choose_spec h).1 _ hx (Classical.choose_spec h).2
  let r := fun x => if f x = f b ∧ g x = g b then b else norm (f x)
  have idr : ∀ x, x ∈ b :: w → r x = x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · simp [r]
    · have no : ¬(f x = f b ∧ g x = g b) := by
        rintro ⟨h₁,h₂⟩
        have := sep x hx a ha (h₁.trans eq.symm)
        subst x
        exact dif h₂
      simp only [r,if_neg no,fix _ hx]
  refine ⟨r,b::w,?_,List.nodup_cons.mpr ⟨nb,nd⟩,?_,by simp;omega⟩
  · intro x y he
    simp only [r,hf x y he.1,hg x y he]
  · intro x hx y hy hxy
    rwa [idr x hx,idr y hy] at hxy

theorem rankCriterion (G : Graph V) (q : Nat) : Relaxed G q ↔ RankTest G q := by
  constructor
  · rintro (h|⟨a,b,e,h⟩)
    · exact .inl h
    by_cases hq : Wide G (q+1)
    · exact .inl hq
    refine .inr ⟨lostAtMostOne h,hq,a,b,e,?_⟩
    obtain ⟨f,u,hf,hn,hs,hl⟩ := h
    refine ⟨f,hf,fun eq => hq ⟨f,u,?_,hn,hs,hl⟩⟩
    intro x y he
    by_cases p : Pair a b x y
    · rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact eq
      · exact eq.symm
    exact hf x y ⟨he,p⟩
  · rintro (h|⟨h,_,a,b,br⟩)
    · exact .inl h
    exact .inr ⟨a,b,br.1,gainOne br h⟩

/- A finite host lists every vertex exactly once. A cycle is represented by
   the vertices and the two orientations of its edges. The cut condition
   says that deletion of any one vertex leaves the cycle connected. -/
structure Host (V : Type) where
  all : List V
  nd : all.Nodup
  full : ∀ x, x ∈ all
structure Cycle (G : Graph V) (n : Nat) where
  s : List V
  nd : s.Nodup
  len : s.length = n
  next : V → V
  prev : V → V
  inside : ∀ x, x ∈ s → next x ∈ s
  inv : ∀ x, x ∈ s → prev (next x) = x
  diff : ∀ x, x ∈ s → next x ≠ prev x
  edge : ∀ x, x ∈ s → G x (next x)
  cut : ∀ (a : V) (P : V → Prop),
    (∀ x, x ∈ s → x ≠ a → next x ≠ a → (P x ↔ P (next x))) →
    ∀ x, x ∈ s → x ≠ a → P x → ∀ y, y ∈ s → y ≠ a → P y

def Simple (G : Graph V) := (∀ x, ¬G x x) ∧ (∀ x y, G x y → G y x)
def Safe (F R B : Graph V) (n s : Nat) :=
  Simple R ∧ Simple B ∧ (∀ x y, x ≠ y → R x y ∨ B x y) ∧
  (∀ x y, F x y ↔ R x y ∧ B x y) ∧ ¬Nonempty (Cycle R n) ∧ ¬Nonempty (Cycle B s)

-- Rooted form of type I. At most the exceptional pair can cross fibres.
structure Rooted (F : Graph V) (q : Nat) where
  u : List V
  nd : u.Nodup
  len : u.length = q
  f : V → V
  fix : ∀ x, x ∈ u → f x = x
  a : V
  b : V
  exc : ∀ x y, F x y → f x = f y ∨ (x ∈ u ∧ y ∈ u ∧ Pair a b x y)

omit [DecidableEq V] in
theorem normalize {u : List V} {f : V → V} (sep : Sep f u) (a : V) :
    ∃ r : V → V, (∀ x, x ∈ u → r x = x) ∧ ∀ x y, f x = f y → r x = r y := by
  classical
  let norm := fun z => if h : ∃ x, x ∈ u ∧ f x = z then Classical.choose h else a
  refine ⟨fun x => norm (f x),?_,fun _ _ e => congrArg norm e⟩
  intro x hx
  have h : ∃ y, y ∈ u ∧ f y = f x := ⟨x,hx,rfl⟩
  simp only [norm,dif_pos h]
  exact sep _ (Classical.choose_spec h).1 _ hx (Classical.choose_spec h).2

theorem rootedIff {F : Graph V} {q : Nat} (hq : 1 ≤ q) :
    Nonempty (Rooted F (q+1)) ↔ RankTest F q := by
  constructor
  · rintro ⟨p⟩
    rw [← rankCriterion]
    have sep : Sep p.f p.u := by
      intro x hx y hy eq
      rwa [p.fix _ hx,p.fix _ hy] at eq
    by_cases e : ∃ x y, F x y ∧ p.f x ≠ p.f y
    · obtain ⟨x,y,h,ne⟩ := e
      have pair := ((p.exc x y h).resolve_left ne).2.2
      refine .inr ⟨x,y,h,p.f,p.u,?_,p.nd,sep,(Nat.le_of_eq p.len.symm)⟩
      intro i j hij
      rcases p.exc i j hij.1 with he|⟨_,_,hp⟩
      · exact he
      exfalso
      apply hij.2
      unfold Pair at *
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    · exact .inl ⟨p.f,p.u,fun x y h => Classical.byContradiction
        (fun ne => e ⟨x,y,h,ne⟩),p.nd,sep,(Nat.le_of_eq p.len.symm)⟩
  · rintro (⟨f,u,hf,nd,sep,len⟩|⟨hw,low,a,b,br⟩)
    · obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos (by omega : 0 < u.length)
      obtain ⟨r,fix,eq⟩ := normalize sep a
      exact ⟨⟨u.take (q+1),nd.sublist (List.take_sublist ..),
        by rw [List.length_take,Nat.min_eq_left len],r,
        fun x hx => fix x ((List.take_sublist ..).subset hx),a,a,
        fun x y e => .inl (eq x y (hf x y e))⟩⟩
    · obtain ⟨f,u,hf,nd,sep,len⟩ := gainOne br hw
      have ne : f a ≠ f b := by
        intro eq
        apply low
        refine ⟨f,u,?_,nd,sep,len⟩
        intro x y e
        by_cases p : Pair a b x y
        · rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact eq
          · exact eq.symm
        exact hf _ _ ⟨e,p⟩
      obtain ⟨w,nw,sw,lw,ha,_⟩ := separate nd sep a
      obtain ⟨t,nt,st,lt,hb,keep⟩ := separate nw sw b
      have hat := keep a ha ne
      have ab : a ≠ b := fun e => ne (congrArg f e)
      have ha' := (List.mem_erase_of_ne ab).mpr hat
      let rest := (t.erase b).erase a
      let v := a :: b :: rest.take (q-1)
      have sub : v ⊆ t := by
        intro x hx
        simp only [v,List.mem_cons] at hx
        rcases hx with rfl|rfl|hx
        · exact hat
        · exact hb
        · exact List.mem_of_mem_erase (List.mem_of_mem_erase ((List.take_sublist ..).subset hx))
      have nv : v.Nodup := by
        simp only [v,List.nodup_cons,List.mem_cons,not_or]
        exact ⟨⟨ab,fun h => (nt.erase b).not_mem_erase ((List.take_sublist ..).subset h)⟩,
          fun h => nt.not_mem_erase (List.mem_of_mem_erase ((List.take_sublist ..).subset h)),
          ((nt.erase _).erase _).sublist (List.take_sublist ..)⟩
      obtain ⟨r,fix,eq⟩ := normalize st a
      refine ⟨⟨v,nv,?_,r,fun x hx => fix x (sub hx),a,b,?_⟩⟩
      · simp only [v,rest,List.length_cons,List.length_take,
          List.length_erase_of_mem ha',List.length_erase_of_mem hb]
        omega
      · intro x y e
        by_cases p : Pair a b x y
        · right
          refine ⟨?_,?_,p⟩ <;> rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [v]
        exact .inl (eq x y (hf x y ⟨e,p⟩))

-- A cycle cannot enter and leave a single-root branch through the same cut vertex.
theorem redBound {R : Graph V} {n : Nat} (c : Cycle R n)
    (u X : List V) (f : V → V) (fix : ∀ x, x ∈ u → f x = x)
    (cover : ∀ x, x ∈ u ∨ x ∈ X)
    (edge : ∀ x y, R x y → (x ∈ u ∧ y ∈ u) ∨ f x = f y) :
    n ≤ u.length ∨ n ≤ X.length + 1 := by
  by_cases sub : c.s ⊆ u
  · exact .inl (c.len ▸ size_le c.nd sub)
  right
  have h : ∃ x, x ∈ c.s ∧ x ∉ u := by
    apply Classical.byContradiction
    intro no
    exact sub (fun x hx => Classical.byContradiction (fun ne => no ⟨x,hx,ne⟩))
  obtain ⟨x,hx,nx⟩ := h
  -- Include x itself in the fibre even if it is a fixed point off u.
  let P := fun y => y ∉ u ∧ f y = f x
  have step : ∀ y, y ∈ c.s → y ≠ f x → c.next y ≠ f x → (P y ↔ P (c.next y)) := by
    intro y hy ny nz
    rcases edge _ _ (c.edge y hy) with h|eq
    · simp [P,h.1,h.2]
    · constructor
      · rintro ⟨_,ey⟩
        have ez := eq.symm.trans ey
        exact ⟨fun hz => nz ((fix _ hz).symm.trans ez),ez⟩
      · rintro ⟨_,ez⟩
        have ey := eq.trans ez
        exact ⟨fun h => ny ((fix _ h).symm.trans ey),ey⟩
  by_cases ux : f x ∈ u
  · have ne : x ≠ f x := fun h => nx (h.symm ▸ ux)
    have bound : c.s ⊆ f x :: X := by
      intro y hy
      by_cases e : y = f x
      · exact List.mem_cons.mpr (.inl e)
      exact List.mem_cons_of_mem _ ((cover y).resolve_left
        (c.cut _ P step x hx ne ⟨nx,rfl⟩ y hy e).1)
    simpa [c.len] using size_le c.nd bound
  · by_cases all : c.s ⊆ X
    · have := size_le c.nd all; rw [← c.len]; omega
    have hy : ∃ y, y ∈ c.s ∧ y ∈ u := by
      apply Classical.byContradiction
      intro no
      exact all (fun y h => (cover y).resolve_left (fun hu => no ⟨y,h,hu⟩))
    obtain ⟨y,hy,yu⟩ := hy
    have e : x ≠ y := by rintro rfl; contradiction
    have propagate : ∀ z, z ∈ c.s → z ≠ y → c.next z ≠ y → (P z ↔ P (c.next z)) := by
      intro z hz _ _
      rcases edge _ _ (c.edge z hz) with hu|eq
      · simp [P,hu.1,hu.2]
      · constructor
        · rintro ⟨_,ez⟩
          have en := eq.symm.trans ez
          exact ⟨fun h => ux ((fix _ h ▸ en : c.next z = f x) ▸ h),en⟩
        · rintro ⟨_,en⟩
          have ez := eq.trans en
          exact ⟨fun h => ux ((fix _ h ▸ ez : z = f x) ▸ h),ez⟩
    have ny : c.next y ≠ y := by
      intro eq
      have inv := c.inv y hy
      rw [eq] at inv
      exact c.diff y hy (eq.trans inv.symm)
    have hn := c.cut y P propagate x hx e ⟨nx,rfl⟩ _ (c.inside y hy) ny
    rcases edge _ _ (c.edge y hy) with hu|eq
    · exact False.elim (hn.1 hu.2)
    · exact False.elim (ux (((fix _ yu).symm.trans (eq.trans hn.2)) ▸ yu))

-- An undirected exceptional pair can occur in only one direction.
theorem blueBound {B : Graph V} {n : Nat} (c : Cycle B n) (X : List V) (a b : V)
    (edge : ∀ x, x ∈ c.s → x ∈ X ∨ c.next x ∈ X ∨ Pair a b x (c.next x)) :
    n ≤ 2 * X.length + 1 := by
  let p := fun x => decide (x ∈ X)
  have left := size_le (c.nd.sublist (List.filter_sublist (p := p))) (w := X)
    (by intro x h; simpa [p] using (List.mem_filter.mp h).2)
  let t := c.s.filter fun x => !(p x)
  have one : ∃ z, ∀ x, x ∈ c.s → Pair a b x (c.next x) → c.next x = z := by
    by_cases h : a ∈ c.s ∧ c.next a = b
    · refine ⟨b,?_⟩
      rintro x hx (⟨rfl,eq⟩|⟨rfl,eq⟩)
      · exact eq
      · have hh := c.inv a h.1
        rw [h.2] at hh
        exact False.elim (c.diff x hx (eq.trans hh.symm))
    · refine ⟨a,?_⟩
      rintro x hx (⟨rfl,eq⟩|⟨rfl,eq⟩)
      · exact False.elim (h ⟨hx,eq⟩)
      · exact eq
  obtain ⟨z,hz⟩ := one
  have sub : t ⊆ c.s := List.filter_sublist.subset
  have right : t.length ≤ (z :: X).length := by
    apply injection (c.nd.sublist List.filter_sublist) c.next
    · intro x hx y hy eq
      exact (c.inv x (sub hx)).symm.trans ((congrArg c.prev eq).trans (c.inv y (sub hy)))
    · intro x hx
      have h : x ∉ X := by simpa [p] using (List.mem_filter.mp hx).2
      rcases (edge x (sub hx)).resolve_left h with ok|exc
      · exact List.mem_cons_of_mem _ ok
      · exact List.mem_cons.mpr (.inl (hz x (sub hx) exc))
  have len : (c.s.filter p).length + t.length = n := (cutLength _ _).trans c.len
  rw [List.length_cons] at right
  omega

theorem complement (H : Host V) (u : List V) (nd : u.Nodup) :
    ∃ X : List V, X.length + u.length = H.all.length ∧
      ∀ x, x ∈ X ↔ x ∉ u := by
  let p := fun x => decide (x ∈ u)
  have iff : ∀ x, x ∈ H.all.filter p ↔ x ∈ u := by
    intro x; simp [p,H.full]
  have h₁ := size_le nd (w := H.all.filter p) (fun x hx => (iff x).mpr hx)
  have h₂ := size_le (H.nd.sublist (List.filter_sublist (p := p))) (w := u)
    (fun x hx => (iff x).mp hx)
  refine ⟨H.all.filter (fun x => !(p x)),?_,?_⟩
  · have := cutLength H.all p; omega
  · intro x; simp [H.full,p]

-- No assumption about the structural classification is needed for this implication.
theorem feasibleOfRank {F : Graph V} (H : Host V) (sf : Simple F)
    {n k : Nat} (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = n-1 + (k-1))
    (r : RankTest F (n-2)) : ∃ R B, Safe F R B n (2*k) := by
  obtain ⟨p⟩ := (rootedIff (by omega : 1 ≤ n-2)).mpr r
  obtain ⟨X,len,mem⟩ := complement H p.u p.nd
  have lu := p.len
  let R : Graph V := fun x y => x ≠ y ∧ ((x ∈ p.u ∧ y ∈ p.u) ∨ F x y)
  let B : Graph V := fun x y => x ≠ y ∧ (x ∈ X ∨ y ∈ X ∨ F x y)
  have fn : ∀ x y, F x y → x ≠ y := by rintro x _ e rfl; exact sf.1 x e
  refine ⟨R,B,⟨fun _ h => h.1 rfl,?_⟩,⟨fun _ h => h.1 rfl,?_⟩,?_,?_,?_,?_⟩
  · rintro x y ⟨ne,h|h⟩
    · exact ⟨Ne.symm ne,.inl ⟨h.2,h.1⟩⟩
    · exact ⟨Ne.symm ne,.inr (sf.2 _ _ h)⟩
  · rintro x y ⟨ne,h|h|h⟩
    · exact ⟨Ne.symm ne,.inr (.inl h)⟩
    · exact ⟨Ne.symm ne,.inl h⟩
    · exact ⟨Ne.symm ne,.inr (.inr (sf.2 _ _ h))⟩
  · intro x y ne
    by_cases hx : x ∈ p.u
    · by_cases hy : y ∈ p.u
      · exact .inl ⟨ne,.inl ⟨hx,hy⟩⟩
      · exact .inr ⟨ne,.inr (.inl ((mem y).mpr hy))⟩
    · exact .inr ⟨ne,.inl ((mem x).mpr hx)⟩
  · intro x y
    constructor
    · intro h; exact ⟨⟨fn x y h,.inr h⟩,⟨fn x y h,.inr (.inr h)⟩⟩
    · rintro ⟨⟨_,h|h⟩,hb⟩
      · exact (hb.2.resolve_left (fun e => (mem x).mp e h.1)).resolve_left
          (fun e => (mem y).mp e h.2)
      · exact h
  · rintro ⟨c⟩
    have cover : ∀ x, x ∈ p.u ∨ x ∈ X := by intro x; rw [mem]; exact Classical.em _
    have h := redBound c p.u X p.f p.fix cover (by
      rintro x y ⟨_,hu|he⟩
      · exact .inl hu
      rcases p.exc _ _ he with eq|⟨hx,hy,_⟩
      · exact .inr eq
      · exact .inl ⟨hx,hy⟩)
    omega
  · rintro ⟨c⟩
    have h := blueBound c X p.a p.b (by
      intro x hx
      have he := c.edge _ hx
      by_cases a : x ∈ p.u
      · by_cases b : c.next x ∈ p.u
        · have hf := (he.2.resolve_left (fun h => (mem _).mp h a)).resolve_left
            (fun h => (mem _).mp h b)
          rcases p.exc _ _ hf with eq|h
          · rw [p.fix x a,p.fix _ b] at eq
            exact False.elim (he.1 eq)
          · exact .inr (.inr h.2.2)
        · exact .inr (.inl ((mem _).mpr b))
      · exact .inl ((mem _).mpr a))
    omega

/- Star extensions on Option V. The fresh vertex is none. The lists
   r and b encode exactly the incident edges present, with no overlap. -/
def adjoin (G : Graph V) (l : List V) : Graph (Option V)
  | none,none => False
  | none,some x | some x,none => x ∈ l
  | some x,some y => G x y

def Attains (F : Graph V) (n s d : Nat) :=
  ∃ (R B : Graph V) (r b : List V), Simple R ∧ Simple B ∧
    (∀ x y, x ≠ y → R x y ∨ B x y) ∧ (∀ x y, F x y ↔ R x y ∧ B x y) ∧
    (r ++ b).Nodup ∧ (r ++ b).length = d ∧
    ¬ Nonempty (Cycle (adjoin R r) n) ∧ ¬ Nonempty (Cycle (adjoin B b) s)

-- A common construction. The optional blue neighbour in U consumes
-- the single exceptional blue pair, so it is used only without a wild U-edge.
theorem starConstruction {F : Graph V} (H : Host V) (sf : Simple F)
    {n k : Nat} (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = n-1 + (k-1))
    (p : Rooted F (n-1)) (z a : V) (hz : z ∈ p.u) (ha : a ∈ p.u) (ne : z ≠ a)
    (extra : Bool) (low : extra = true → Invariant F p.f) :
    Attains F n (2*k) (k + extra.toNat) := by
  let X := H.all.filter fun x => decide (x ∉ p.u)
  have nx : X.Nodup := H.nd.sublist List.filter_sublist
  have mem : ∀ x, x ∈ X ↔ x ∉ p.u := by intro x; simp [X,H.full]
  obtain ⟨w,lw,mw⟩ := complement H p.u p.nd
  have len : X.length = k-1 := by
    have l := size_le nx (w := w) (fun x h => (mw x).mpr ((mem x).mp h))
    have cut := cutLength H.all (fun x => decide (x ∉ p.u))
    have sub : (H.all.filter (fun x => !decide (x ∉ p.u))) ⊆ p.u := by
      intro x hx; simpa using (List.mem_filter.mp hx).2
    have t := size_le (H.nd.sublist List.filter_sublist) sub
    have lp := p.len
    unfold X at *
    omega
  let R : Graph V := fun x y => x ≠ y ∧ ((x ∈ p.u ∧ y ∈ p.u) ∨ F x y)
  let B : Graph V := fun x y => x ≠ y ∧ (x ∈ X ∨ y ∈ X ∨ F x y)
  let b := if extra then a :: X else X
  have nb : ∀ x, x ∈ b → x ∈ X ∨ (extra = true ∧ x = a) := by
    intro x h
    cases extra <;> simp [b] at h ⊢
    · exact h
    · exact h.symm
  have fn : ∀ x y, F x y → x ≠ y := by rintro x _ e rfl; exact sf.1 x e
  refine ⟨R,B,[z],b,⟨fun _ h => h.1 rfl,?_⟩,⟨fun _ h => h.1 rfl,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · rintro x y ⟨d,h|h⟩
    · exact ⟨Ne.symm d,.inl ⟨h.2,h.1⟩⟩
    · exact ⟨Ne.symm d,.inr (sf.2 _ _ h)⟩
  · rintro x y ⟨d,h|h|h⟩
    · exact ⟨Ne.symm d,.inr (.inl h)⟩
    · exact ⟨Ne.symm d,.inl h⟩
    · exact ⟨Ne.symm d,.inr (.inr (sf.2 _ _ h))⟩
  · intro x y d
    by_cases hx : x ∈ p.u
    · by_cases hy : y ∈ p.u
      · exact .inl ⟨d,.inl ⟨hx,hy⟩⟩
      · exact .inr ⟨d,.inr (.inl ((mem y).mpr hy))⟩
    · exact .inr ⟨d,.inl ((mem x).mpr hx)⟩
  · intro x y
    constructor
    · intro h; exact ⟨⟨fn x y h,.inr h⟩,⟨fn x y h,.inr (.inr h)⟩⟩
    · rintro ⟨⟨_,h|h⟩,hb⟩
      · exact (hb.2.resolve_left (fun e => (mem x).mp e h.1)).resolve_left
          (fun e => (mem y).mp e h.2)
      · exact h
  · have nz : z ∉ X := fun h => (mem _).mp h hz
    have na : a ∉ X := fun h => (mem _).mp h ha
    cases extra <;> simp [b,List.nodup_cons,ne,nz,na,nx]
  · cases extra <;> simp [b,len,Bool.toNat] <;> omega
  · rintro ⟨c⟩
    let f : Option V → Option V := fun x => some (p.f (x.getD z))
    have h := redBound c (p.u.map some) (none :: X.map some) f (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      simp [f,p.fix x hx]) (by
      intro y
      cases y with
      | none => simp
      | some x => simp [mem]; exact Classical.em _) (by
      intro x y he
      cases x <;> cases y <;> simp only [adjoin,List.mem_singleton] at he
      · right; simp [f,he]
      · right; simp [f,he]
      · rcases he.2 with h|e
        · exact .inl ⟨List.mem_map_of_mem h.1,List.mem_map_of_mem h.2⟩
        rcases p.exc _ _ e with h|h
        · right; simp [f,h]
        exact .inl ⟨List.mem_map_of_mem h.1,List.mem_map_of_mem h.2.1⟩)
    simp only [List.length_map,List.length_cons,p.len,len] at h
    omega
  · rintro ⟨c⟩
    let i : Option V := if extra then none else some p.a
    let j := some (if extra then a else p.b)
    have he : ∀ x y, adjoin B b x y → x ∈ X.map some ∨ y ∈ X.map some ∨ Pair i j x y := by
      intro x y h
      cases x <;> cases y <;> simp only [adjoin] at h
      · rcases nb _ h with hx|⟨e,rfl⟩
        · exact .inr (.inl (List.mem_map_of_mem hx))
        · simp [Pair,i,j,e]
      · rcases nb _ h with hx|⟨e,rfl⟩
        · exact .inl (List.mem_map_of_mem hx)
        · simp [Pair,i,j,e]
      · rename_i x y
        by_cases hx : x ∈ X
        · exact .inl (List.mem_map_of_mem hx)
        by_cases hy : y ∈ X
        · exact .inr (.inl (List.mem_map_of_mem hy))
        have xu := Classical.byContradiction (fun e => hx ((mem x).mpr e))
        have yu := Classical.byContradiction (fun e => hy ((mem y).mpr e))
        have e := (h.2.resolve_left hx).resolve_left hy
        have dif : p.f x ≠ p.f y := by rw [p.fix _ xu,p.fix _ yu]; exact h.1
        have off : extra ≠ true := fun flag => dif (low flag x y e)
        have pair := ((p.exc _ _ e).resolve_left dif).2.2
        exact .inr (.inr (by simpa [Pair,i,j,off] using pair))
    have bound := blueBound c (X.map some) i j (fun _ hx => he _ _ (c.edge _ hx))
    rw [List.length_map,len] at bound
    omega

omit [DecidableEq V] in
theorem twoRoots {u : List V} (nd : u.Nodup) (h : 2 ≤ u.length) :
    ∃ z a, z ∈ u ∧ a ∈ u ∧ z ≠ a := by
  match u with
  | [] => simp at h
  | [_] => simp at h
  | z::a::l =>
    exact ⟨z,a,by simp,by simp,fun he => (List.nodup_cons.mp nd).1 (by simp [he])⟩

theorem rankStar {F : Graph V} (H : Host V) (sf : Simple F)
    {n k : Nat} (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = n-1 + (k-1))
    (r : RankTest F (n-2)) : Attains F n (2*k) k := by
  obtain ⟨p⟩ := (rootedIff (by omega : 1 ≤ n-2)).mpr r
  rw [show n-2+1 = n-1 by omega] at p
  obtain ⟨z,a,hz,ha,ne⟩ := twoRoots p.nd (by rw [p.len];omega)
  exact starConstruction H sf hk hn order p z a hz ha ne false (by simp)

theorem lowStar {F : Graph V} (H : Host V) (sf : Simple F)
    {n k : Nat} (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = n-1 + (k-1))
    (r : Wide F (n-1)) : Attains F n (2*k) (k+1) := by
  obtain ⟨f,u,inv,nd,sep,len⟩ := r
  obtain ⟨z,a,hz,ha,ne⟩ := twoRoots (nd.sublist (List.take_sublist (n-1) u))
    (by rw [List.length_take];omega)
  obtain ⟨g,fix,hg⟩ := normalize sep a
  have h : Invariant F g := fun x y e => hg x y (inv x y e)
  let p : Rooted F (n-1) := ⟨u.take (n-1),nd.sublist (List.take_sublist ..),
    by rw [List.length_take,Nat.min_eq_left len],g,
    fun x hx => fix x ((List.take_sublist ..).subset hx),z,a,fun x y e => .inl (h x y e)⟩
  exact starConstruction H sf hk hn order p z a hz ha ne true (fun _ => h)

-- The successor of a finite cycle is surjective on its support.
theorem incoming {G : Graph V} {n : Nat} (c : Cycle G n) (x : V) (hx : x ∈ c.s) :
    ∃ y, y ∈ c.s ∧ c.next y = x := by
  apply Classical.byContradiction
  intro no
  have bound : c.s.length ≤ (c.s.erase x).length := by
    apply injection c.nd c.next
    · intro a ha b hb e
      exact (c.inv _ ha).symm.trans ((congrArg c.prev e).trans (c.inv _ hb))
    · intro y hy
      exact (List.mem_erase_of_ne (fun e => no ⟨y,hy,e⟩)).mpr (c.inside _ hy)
  rw [List.length_erase_of_mem hx] at bound
  have := List.length_pos_of_mem hx
  omega

theorem leafOff {G : Graph V} {n : Nat} (c : Cycle G n) (x z : V)
    (out : ∀ y, G x y → y = z) (back : ∀ y, G y x → y = z) : x ∉ c.s := by
  intro hx
  obtain ⟨y,hy,e⟩ := incoming c x hx
  have h := c.edge _ hy
  rw [e] at h
  have i := c.inv _ hy
  rw [e] at i
  exact c.diff _ hx ((out _ (c.edge _ hx)).trans (i.trans (back _ h)).symm)

-- At most m non-isolates, expressed as at least n-1 isolated vertices.
def SmallSupport (F : Graph V) (q : Nat) :=
  ∃ u : List V, u.Nodup ∧ q ≤ u.length ∧ ∀ x, x ∈ u → ∀ y, ¬F x y

theorem topStar {F : Graph V} (H : Host V) (sf : Simple F)
    {n k : Nat} (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = n-1 + (k-1))
    (h : SmallSupport F (n-1)) : Attains F n (2*k) (k+2) := by
  obtain ⟨w,nw,lw,iso⟩ := h
  let u := w.take (n-1)
  have nd := nw.sublist (List.take_sublist (n-1) w)
  have lu : u.length = n-1 := by simp [u,Nat.min_eq_left lw]
  obtain ⟨z,a,b,hz,ha,hb,za,zb,ab⟩ :
      ∃ z a b, z ∈ u ∧ a ∈ u ∧ b ∈ u ∧ z ≠ a ∧ z ≠ b ∧ a ≠ b := by
    have hu : u.Nodup := nd
    obtain ⟨z,a,hz,ha,za⟩ := twoRoots hu (by omega)
    have ha' := (List.mem_erase_of_ne (Ne.symm za)).mpr ha
    obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos (show 0 < ((u.erase z).erase a).length by
      rw [List.length_erase_of_mem ha', List.length_erase_of_mem hz];omega)
    have h' := List.mem_of_mem_erase hb
    exact ⟨z,a,b,hz,ha,List.mem_of_mem_erase h',za,
      fun e => hu.not_mem_erase (e.symm ▸ h'),
      fun e => (hu.erase z).not_mem_erase (e.symm ▸ hb)⟩
  let X := H.all.filter fun x => decide (x ∉ u)
  have nx : X.Nodup := H.nd.sublist List.filter_sublist
  have mem : ∀ x, x ∈ X ↔ x ∉ u := by intro x; simp [X,H.full]
  have len : X.length = k-1 := by
    have cut := cutLength H.all (fun x => decide (x ∉ u))
    have sub : ∀ x, x ∈ H.all.filter (fun x => !decide (x ∉ u)) ↔ x ∈ u := by
      intro x; simp [H.full]
    have t := size_le (H.nd.sublist List.filter_sublist) (w:=u) (fun x hx => (sub x).mp hx)
    have l := size_le (show u.Nodup from nd) (fun x hx => (sub x).mpr hx)
    unfold X
    omega
  have pure : ∀ x y, F x y → x ∈ X ∧ y ∈ X := by
    intro x y e
    exact ⟨(mem _).mpr (fun hx => iso _ ((List.take_sublist ..).subset hx) y e),
      (mem _).mpr (fun hy => iso _ ((List.take_sublist ..).subset hy) x (sf.2 _ _ e))⟩
  have nz : z ∉ X := fun h => (mem _).mp h hz
  have na : a ∉ X := fun h => (mem _).mp h ha
  have nb : b ∉ X := fun h => (mem _).mp h hb
  let R : Graph V := fun x y => x ≠ y ∧ ((x ∈ u ∧ y ∈ u) ∨ x = z ∨ y = z ∨ F x y)
  let B : Graph V := fun x y => x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (x ∈ X ∨ y ∈ X)
  refine ⟨R,B,[b],z::a::X,⟨fun _ h => h.1 rfl,?_⟩,⟨fun _ h => h.1 rfl,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · rintro x y ⟨ne,h|h|h|h⟩
    · exact ⟨Ne.symm ne,.inl h.symm⟩
    · exact ⟨Ne.symm ne,.inr (.inr (.inl h))⟩
    · exact ⟨Ne.symm ne,.inr (.inl h)⟩
    · exact ⟨Ne.symm ne,.inr (.inr (.inr (sf.2 _ _ h)))⟩
  · rintro x y ⟨ne,xz,yz,h⟩; exact ⟨Ne.symm ne,yz,xz,h.symm⟩
  · intro x y ne
    by_cases h : (x ∈ u ∧ y ∈ u) ∨ x = z ∨ y = z ∨ F x y
    · exact .inl ⟨ne,h⟩
    simp only [not_or] at h
    refine .inr ⟨ne,h.2.1,h.2.2.1,?_⟩
    by_cases hx : x ∈ u
    · exact .inr ((mem _).mpr (fun hy => h.1 ⟨hx,hy⟩))
    exact .inl ((mem _).mpr hx)
  · intro x y
    constructor
    · intro e
      have ne : x ≠ y := by rintro rfl; exact sf.1 x e
      obtain ⟨xx,yy⟩ := pure x y e
      exact ⟨⟨ne,.inr (.inr (.inr e))⟩,ne,fun h => nz (h ▸ xx),fun h => nz (h ▸ yy),.inl xx⟩
    · rintro ⟨⟨_,h⟩,_,xz,yz,h'⟩
      have no : ¬(x ∈ u ∧ y ∈ u) := by
        rintro ⟨xu,yu⟩
        exact h'.elim (fun i => (mem _).mp i xu) (fun i => (mem _).mp i yu)
      exact ((h.resolve_left no).resolve_left xz).resolve_left yz
  · simp [List.nodup_cons,Ne.symm zb,Ne.symm ab,za,nb,nz,na,nx]
  · simp [len];omega
  · rintro ⟨c⟩
    let f : Option V → Option V
      | none => some b
      | some x => if x ∈ u then some x else some z
    have h := redBound c (u.map some) (none :: X.map some) f (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      simp [f,hx]) (by
      intro y; cases y <;> simp [mem];exact Classical.em _) (by
      intro x y he
      cases x <;> cases y <;> simp only [adjoin,List.mem_singleton] at he
      · right; simp [f,he,hb]
      · right; simp [f,he,hb]
      · rename_i x y
        rcases he.2 with h|rfl|rfl|e
        · exact .inl ⟨List.mem_map_of_mem h.1,List.mem_map_of_mem h.2⟩
        · by_cases hy : y ∈ u
          · left; simp [hz,hy]
          · right; simp [f,hz,hy]
        · by_cases hx : x ∈ u
          · left; simp [hz,hx]
          · right; simp [f,hz,hx]
        · right; simp [f,(mem _).mp (pure _ _ e).1,(mem _).mp (pure _ _ e).2])
    simp only [List.length_map,List.length_cons,lu,len] at h
    omega
  · rintro ⟨c⟩
    have absent := leafOff c (some z) none
      (by intro y; cases y <;> simp [adjoin,B])
      (by intro y; cases y <;> simp [adjoin,B])
    have bound := blueBound c (X.map some) none (some a) (by
      intro x hx
      have he := c.edge x hx
      have nc : c.next x ≠ some z := fun e => absent (e ▸ c.inside _ hx)
      have xc : x ≠ some z := fun e => absent (e ▸ hx)
      generalize c.next x = y at he nc ⊢
      cases x <;> cases y <;> simp [adjoin,Pair,B] at he nc xc ⊢
      · rcases he with e|e|e
        · contradiction
        · exact .inr e
        · exact .inl e
      · rcases he with e|e|e
        · contradiction
        · exact .inr e
        · exact .inl e
      · exact he.2.2.2)
    rw [List.length_map,len] at bound
    omega

/- Unified construction for tests A and B. In A take X to be the k-vertex
   component after deleting the bridge, less its root z. In B take X to be
   the specified component, and z an endpoint unique to the first spare edge.
   "block" removes all blue crossings at z in the latter construction. -/
structure Split (V : Type) (q m : Nat) where
  u : List V
  x : List V
  lu : u.length = q
  lx : x.length = m
  nu : u.Nodup
  nx : x.Nodup
  mem : ∀ i, i ∈ x ↔ i ∉ u

omit [DecidableEq V] in
theorem completeBlue {F B : Graph V} (sf : Simple F) (sb : Simple B)
    (incl : ∀ x y, F x y → B x y) :
    let R : Graph V := fun x y => x ≠ y ∧ (¬ B x y ∨ F x y)
    Simple R ∧ (∀ x y, x ≠ y → R x y ∨ B x y) ∧ (∀ x y, F x y ↔ R x y ∧ B x y) := by
  refine ⟨⟨fun _ h => h.1 rfl,?_⟩,?_,?_⟩
  · rintro x y ⟨ne,h|h⟩
    · exact ⟨Ne.symm ne,.inl (fun e => h (sb.2 _ _ e))⟩
    · exact ⟨Ne.symm ne,.inr (sf.2 _ _ h)⟩
  · intro x y ne
    by_cases e : B x y
    · exact .inr e
    exact .inl ⟨ne,.inl e⟩
  · intro x y
    constructor
    · intro h
      exact ⟨⟨by rintro rfl;exact sf.1 x h,.inr h⟩,incl _ _ h⟩
    · rintro ⟨⟨_,e⟩,h⟩
      exact e.resolve_left (fun no => no h)

theorem specialStar {F : Graph V} (sf : Simple F)
    {n k : Nat} (hk : 3 ≤ k) (hn : 2*k ≤ n) (p : Split V (n-1) (k-1))
    (z a d e t : V) (hz : z ∈ p.u) (ha : a ∈ p.u) (za : z ≠ a)
    (block : Bool)
    (cross : ∀ i j, i ∈ p.x → j ∈ p.u → F i j → j = z ∧ block = false)
    (spare : ∀ i j, i ∈ p.u → j ∈ p.u → F i j →
      Pair d e i j ∨ (block = true ∧ Pair z t i j))
    (avoid : block = true → z ≠ d ∧ z ≠ e) :
    Attains F n (2*k) (k+1) := by
  let B : Graph V := fun i j => i ≠ j ∧
    (((i ∈ p.x ∨ j ∈ p.x) ∧ (block = false ∨ (i ≠ z ∧ j ≠ z))) ∨ F i j)
  let R : Graph V := fun i j => i ≠ j ∧ (¬ B i j ∨ F i j)
  have sb : Simple B := by
    refine ⟨fun _ h => h.1 rfl,?_⟩
    rintro i j ⟨ne,⟨h,h'⟩|h⟩
    · exact ⟨Ne.symm ne,.inl ⟨h.symm,h'.imp_right And.symm⟩⟩
    · exact ⟨Ne.symm ne,.inr (sf.2 _ _ h)⟩
  obtain ⟨sr,cover,exactF⟩ := completeBlue sf sb (fun i j h =>
    ⟨by rintro rfl;exact sf.1 i h,.inr h⟩)
  have nz : z ∉ p.x := fun h => (p.mem _).mp h hz
  have na : a ∉ p.x := fun h => (p.mem _).mp h ha
  have root : ∀ i j, i ∈ p.x → j ∈ p.u → R i j → j = z := by
    intro i j hi hj r
    rcases r.2 with no|f
    · apply Classical.byContradiction
      intro ne
      exact no ⟨r.1,.inl ⟨.inl hi,.inr ⟨fun h => nz (h ▸ hi),ne⟩⟩⟩
    · exact (cross _ _ hi hj f).1
  refine ⟨R,B,z::p.x,[a],sr,sb,cover,exactF,?_,?_,?_,?_⟩
  · change (z :: (p.x ++ [a])).Nodup
    refine List.nodup_cons.mpr ⟨by simp [nz,za],List.pairwise_append.mpr ⟨p.nx,by simp,?_⟩⟩
    intro i hi j hj
    simp only [List.mem_singleton] at hj
    subst j
    exact fun h => na (h ▸ hi)
  · simp [p.lx];omega
  · rintro ⟨c⟩
    let f : Option V → Option V
      | none => some z
      | some i => if i ∈ p.u then some i else some z
    have h := redBound c (p.u.map some) (none :: p.x.map some) f (by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      simp [f,hi]) (by
      intro y; cases y <;> simp [p.mem];exact Classical.em _) (by
      intro i j he
      cases i <;> cases j <;> simp only [adjoin,List.mem_cons] at he
      · right; rcases he with rfl|h
        · simp [f,hz]
        · simp [f,(p.mem _).mp h]
      · right; rcases he with rfl|h
        · simp [f,hz]
        · simp [f,(p.mem _).mp h]
      · rename_i i j
        by_cases hi : i ∈ p.u <;> by_cases hj : j ∈ p.u
        · left;simp [hi,hj]
        · right;simp [f,hi,hj,root j i ((p.mem _).mpr hj) hi (sr.2 _ _ he)]
        · right;simp [f,hi,hj,root i j ((p.mem _).mpr hi) hj he]
        · right;simp [f,hi,hj])
    simp only [List.length_map,List.length_cons,p.lu,p.lx] at h
    omega
  · rintro ⟨c⟩
    have no := leafOff c none (some a) (by intro y;cases y <;> simp [adjoin])
      (by intro y;cases y <;> simp [adjoin])
    have noZ : block = true → some z ∉ c.s := by
      intro flag
      have only : ∀ i, B z i → i = t := by
        intro i h
        have f := h.2.resolve_left (by simp [flag])
        by_cases hi : i ∈ p.u
        · rcases spare z i hz hi f with h|h
          · have := avoid flag
            simp [Pair,this.1,this.2] at h
          · rcases h.2 with h|h
            · exact h.2
            · exact h.2.trans h.1
        have := (cross i z ((p.mem _).mpr hi) hz (sf.2 _ _ f)).2
        simp [flag] at this
      exact leafOff c (some z) (some t)
        (by intro y;cases y <;> simp [adjoin,za];exact only _)
        (by intro y;cases y <;> simp [adjoin,za];exact fun h => only _ (sb.2 _ _ h))
    have bound := blueBound c (p.x.map some) (some d) (some e) (by
      intro i hi
      have hj := c.inside _ hi
      have he := c.edge _ hi
      generalize c.next i = j at hj he ⊢
      cases i <;> cases j
      · exact False.elim (no hi)
      · exact False.elim (no hi)
      · exact False.elim (no hj)
      rename_i i j
      by_cases xi : i ∈ p.x
      · exact .inl (List.mem_map_of_mem xi)
      by_cases xj : j ∈ p.x
      · exact .inr (.inl (List.mem_map_of_mem xj))
      have iu : i ∈ p.u := Classical.byContradiction (fun h => xi ((p.mem i).mpr h))
      have ju : j ∈ p.u := Classical.byContradiction (fun h => xj ((p.mem j).mpr h))
      change B i j at he
      have ff := he.2.resolve_left (fun h => h.1.elim xi xj)
      rcases spare i j iu ju ff with h|⟨flag,h⟩
      · exact .inr (.inr (by simpa [Pair] using h))
      · rcases h with h|h
        · exact False.elim (noZ flag (h.1 ▸ hi))
        · exact False.elim (noZ flag (h.2 ▸ hj)))
    rw [List.length_map,p.lx] at bound
    omega

-- A bipartite cycle has even length, by counting both directions of the cut.
theorem evenCycle {G : Graph V} {n : Nat} (c : Cycle G n) (p : V → Bool)
    (cross : ∀ x, x ∈ c.s → p x ≠ p (c.next x)) : n % 2 = 0 := by
  have step : ∀ t : V → Bool, (∀ x, x ∈ c.s → t x ≠ t (c.next x)) →
      (c.s.filter t).length ≤ (c.s.filter fun x => !(t x)).length := by
    intro t h
    apply injection (c.nd.sublist List.filter_sublist) c.next
    · intro x hx y hy eq
      exact (c.inv _ (List.mem_filter.mp hx).1).symm.trans
        ((congrArg c.prev eq).trans (c.inv _ (List.mem_filter.mp hy).1))
    · intro x hx
      obtain ⟨mem,yes⟩ := List.mem_filter.mp hx
      refine List.mem_filter.mpr ⟨c.inside _ mem,?_⟩
      have ne := h x mem
      simp [yes] at ne
      simp [ne]
  have h₁ := step p cross
  have h₂ := step (fun x => !(p x)) (by intro x hx;simpa using cross x hx)
  simp only [Bool.not_not] at h₂
  have h := cutLength c.s p
  rw [Nat.le_antisymm h₁ h₂] at h
  have l := c.len
  omega

-- A cycle cannot use a unique crossing. Cutting at one endpoint makes
-- the side constant, and its two neighbours cannot both be the other end.
theorem oneCross {G : Graph V} {n : Nat} (c : Cycle G n) (p : V → Prop) (a b : V)
    (cross : ∀ x, x ∈ c.s → (p x ↔ p (c.next x)) ∨ Pair a b x (c.next x)) :
    ∀ x, x ∈ c.s → ∀ y, y ∈ c.s → (p x ↔ p y) := by
  have step : ∀ x, x ∈ c.s → x ≠ a → c.next x ≠ a → (p x ↔ p (c.next x)) := by
    intro x hx xa na
    exact (cross _ hx).resolve_right (fun h => h.elim (fun t => xa t.1) (fun t => na t.2))
  have agree : ∀ x, x ∈ c.s → x ≠ a → ∀ y, y ∈ c.s → y ≠ a → (p x ↔ p y) :=
    fun x hx xa y hy ya => ⟨fun h => c.cut _ p step x hx xa h y hy ya,
      fun h => c.cut _ p step y hy ya h x hx xa⟩
  by_cases ha : a ∈ c.s
  · obtain ⟨y,hy,eq⟩ := incoming c a ha
    have inv := c.inv _ hy
    rw [eq] at inv
    have dif : c.next a ≠ y := fun he => c.diff _ ha (he.trans inv.symm)
    have ya : y ≠ a := by rintro rfl;exact dif eq
    have na : c.next a ≠ a := by
      intro he
      have hh := c.inv _ ha
      rw [he] at hh
      exact c.diff _ ha (he.trans hh.symm)
    have base : p a ↔ p (c.next a) := by
      rcases cross _ ha with ok|bad
      · exact ok
      have e : c.next a = b := bad.elim (fun t => t.2) (fun t => False.elim (na t.2))
      have h := cross _ hy
      rw [eq] at h
      rcases h with ok|bad
      · exact ok.symm.trans (agree y hy ya _ (c.inside _ ha) na)
      exact False.elim (bad.elim (fun t => ya t.1) (fun t => dif (e.trans t.1.symm)))
    have all : ∀ x, x ∈ c.s → (p x ↔ p (c.next a)) := by
      intro x hx
      by_cases xa : x = a
      · exact xa.symm ▸ base
      exact agree _ hx xa _ (c.inside _ ha) na
    exact fun x hx y hy => (all _ hx).trans (all _ hy).symm
  exact fun x hx y hy => agree x hx (fun e => ha (e ▸ hx)) y hy (fun e => ha (e ▸ hy))

theorem balancedStar {F : Graph V} (sf : Simple F) {n k : Nat}
    (odd : n % 2 = 1) (hk : 3 ≤ k) (p : Split V (2*k-1) (2*k-1))
    (a b : V) (ua : a ∈ p.u) (xb : b ∈ p.x)
    (wild : ∀ i j, F i j → Pair a b i j) :
    Attains F n (2*k) (2*k) := by
  let R : Graph V := fun i j => ¬(i ∈ p.u ↔ j ∈ p.u)
  let B : Graph V := fun i j => i ≠ j ∧ ((i ∈ p.u ↔ j ∈ p.u) ∨ F i j)
  have nb := (p.mem b).mp xb
  have rf : ∀ i j, F i j → R i j := by
    intro i j e
    rcases wild _ _ e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [R,ua,nb]
  refine ⟨R,B,p.u,[b],⟨fun _ h => h Iff.rfl,fun _ _ h e => h e.symm⟩,
    ⟨fun _ h => h.1 rfl,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · rintro i j ⟨ne,h|h⟩
    · exact ⟨Ne.symm ne,.inl h.symm⟩
    · exact ⟨Ne.symm ne,.inr (sf.2 _ _ h)⟩
  · intro i j ne
    by_cases h : i ∈ p.u ↔ j ∈ p.u
    · exact .inr ⟨ne,.inl h⟩
    exact .inl h
  · intro i j
    exact ⟨fun h => ⟨rf _ _ h,by rintro rfl;exact sf.1 i h,.inr h⟩,
      fun h => h.2.2.resolve_left h.1⟩
  · refine List.pairwise_append.mpr ⟨p.nu,by simp,?_⟩
    intro i hi j hj
    simp only [List.mem_singleton] at hj
    exact fun e => nb ((e.trans hj) ▸ hi)
  · simp [p.lu];omega
  · rintro ⟨c⟩
    let side := fun x : Option V => decide (x ∈ p.u.map some)
    have h := evenCycle c side (by
      intro x hx
      have he := c.edge _ hx
      generalize c.next x = y at he ⊢
      cases x <;> cases y <;> simp [adjoin,side,R] at he ⊢
      · exact he
      · exact he
      · exact he)
    omega
  · rintro ⟨c⟩
    have no := leafOff c none (some b) (by intro y;cases y <;> simp [adjoin])
      (by intro y;cases y <;> simp [adjoin])
    have agree := oneCross c (fun x => x ∈ p.u.map some) (some a) (some b) (by
      intro x hx
      have he := c.edge _ hx
      have hy := c.inside _ hx
      generalize c.next x = y at he hy ⊢
      cases x <;> cases y
      · exact False.elim (no hx)
      · exact False.elim (no hx)
      · exact False.elim (no hy)
      rcases he.2 with e|e
      · left; simpa using e
      · right; simpa [Pair] using wild _ _ e)
    by_cases sub : c.s ⊆ p.u.map some
    · have h := size_le c.nd sub
      rw [List.length_map,p.lu,c.len] at h
      omega
    have sub' : c.s ⊆ p.x.map some := by
      intro x hx
      have ne : x ∉ p.u.map some := fun e => sub (fun y hy => (agree x hx y hy).mp e)
      cases x
      · exact False.elim (no hx)
      · simpa [p.mem] using ne
    have h := size_le c.nd sub'
    rw [List.length_map,p.lx,c.len] at h
    omega

/- Necessity of the rank bound from the structural cases in Section 2.
   In II delete the exceptional edge a b and omit c from U, labelling
   everyone outside U by the outside representative w (the surviving pair is c d).
   In III, after deleting xy, all edges are on a triple. -/
theorem afterOne {F : Graph V} {q : Nat} (a b : V)
    (h : Wide (dropEdge F a b) (q+1)) : RankTest F q := by
  rw [← rankCriterion]
  by_cases e : F a b
  · exact .inr ⟨a,b,e,h⟩
  by_cases e' : F b a
  · right
    refine ⟨b,a,e',?_⟩
    have eq : dropEdge F b a = dropEdge F a b := by
      funext x y
      simp [dropEdge,Pair,or_comm]
    rw [eq]
    exact h
  left
  obtain ⟨f,u,hf,nd,sep,len⟩ := h
  refine ⟨f,u,?_,nd,sep,len⟩
  intro x y he
  apply hf
  refine ⟨he,?_⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact e he
  · exact e' he

theorem typeIIrank {F : Graph V} {q : Nat} (u : List V) (nd : u.Nodup)
    (len : u.length = q+1) (w : V) (hw : w ∉ u) (a b c d : V) (hc : c ∈ u) (hd : d ∈ u) (cd : c ≠ d)
    (edges : ∀ i j, F i j → (i ∉ u ∧ j ∉ u) ∨ Pair a b i j ∨ Pair c d i j) :
    RankTest F q := by
  apply afterOne a b
  let f := fun x => if x ∈ u then (if x = c then d else x) else w
  have fix : ∀ i, i ∈ w :: u.erase c → f i = i := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · simp [f,hw]
    have ne : i ≠ c := fun e => nd.not_mem_erase (e ▸ h)
    simp [f,List.mem_of_mem_erase h,ne]
  refine ⟨f,w :: u.erase c,?_,?_,?_,?_⟩
  · intro i j e
    rcases edges _ _ e.1 with h|h|h
    · simp [f,h.1,h.2]
    · exact False.elim (e.2 h)
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [f,hc,hd,Ne.symm cd]
  · exact List.nodup_cons.mpr ⟨fun h => hw (List.mem_of_mem_erase h),nd.erase _⟩
  · intro i hi j hj eq
    rwa [fix i hi,fix j hj] at eq
  · rw [List.length_cons,List.length_erase_of_mem hc,len]
    omega

theorem typeIIIrank {F : Graph V} (H : Host V) (order : H.all.length = 7)
    (x y a b c : V) (ab : a ≠ b)
    (edges : ∀ i j, F i j → Pair x y i j ∨
      ((i = a ∨ i = b ∨ i = c) ∧ (j = a ∨ j = b ∨ j = c))) :
    RankTest F 4 := by
  apply afterOne x y
  let f := fun i => if i = a ∨ i = b then c else i
  have fix : ∀ i, i ∈ (H.all.erase a).erase b → f i = i := by
    intro i hi
    exact if_neg (by
      rintro (rfl|rfl)
      · exact H.nd.not_mem_erase (List.mem_of_mem_erase hi)
      · exact (H.nd.erase a).not_mem_erase hi)
  refine ⟨f,(H.all.erase a).erase b,?_,(H.nd.erase a).erase b,?_,?_⟩
  · intro i j e
    obtain ⟨hi,hj⟩ := (edges i j e.1).resolve_left e.2
    have coll : ∀ t, t = a ∨ t = b ∨ t = c → f t = c := by
      rintro t (rfl|rfl|rfl) <;> simp [f]
    exact (coll i hi).trans (coll j hj).symm
  · intro i hi j hj eq
    rwa [fix i hi,fix j hj] at eq
  · have hb := (List.mem_erase_of_ne (Ne.symm ab)).mpr (H.full b)
    rw [List.length_erase_of_mem hb,List.length_erase_of_mem (H.full a),order]
    decide

/- Proposition 4, for the rank test. A forest has every edge a bridge.
   In a bridgeless graph a pair is a two-edge cut precisely when the
   second edge becomes a bridge after deletion of the first. -/
def Minimal (F : Graph V) (q : Nat) :=
  ¬ RankTest F q ∧ ∀ a b, F a b → RankTest (dropEdge F a b) q
def Forest (F : Graph V) := ∀ a b, F a b → Bridge F a b
def TwoCuts (F : Graph V) := ∀ a b, F a b → HasBridge (dropEdge F a b)

omit [DecidableEq V] in
theorem shrink {F : Graph V} {q : Nat} (h : Wide F (q+1)) : Wide F q := by
  obtain ⟨f,u,hf,nd,sep,len⟩ := h
  exact ⟨f,u,hf,nd,sep,by omega⟩

omit [DecidableEq V] in
theorem monotone {F : Graph V} {q : Nat} (h : Wide F q) (a b : V) :
    Wide (dropEdge F a b) q := by
  obtain ⟨f,u,hf,nd,sep,len⟩ := h
  exact ⟨f,u,fun i j e => hf _ _ e.1,nd,sep,len⟩

omit [DecidableEq V] in
theorem newBridge {F : Graph V} {q : Nat} {a b : V} (e : F a b)
    (no : ¬ Wide F q) (h : Wide (dropEdge F a b) q) : Bridge F a b := by
  obtain ⟨f,u,hf,nd,sep,len⟩ := h
  refine ⟨e,f,hf,fun eq => no ⟨f,u,?_,nd,sep,len⟩⟩
  intro x y he
  by_cases p : Pair a b x y
  · rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact eq
    · exact eq.symm
  exact hf x y ⟨he,p⟩

omit [DecidableEq V] in
theorem bridgeSurvives {F : Graph V} {a b x y : V} (br : Bridge F x y)
    (e : dropEdge F a b x y) : Bridge (dropEdge F a b) x y := by
  obtain ⟨_,f,hf,ne⟩ := br
  exact ⟨e,f,fun i j h => hf i j ⟨h.1.1,h.2⟩,ne⟩

theorem minimalCriterion (H : Host V) {F : Graph V} {q : Nat} (hq : q+2 ≤ H.all.length) :
    Minimal F (q+1) ↔
      (Wide F q ∧ ¬Wide F (q+1) ∧ Forest F) ∨
      (Wide F (q+1) ∧ ¬Wide F (q+2) ∧ ¬HasBridge F ∧ TwoCuts F) := by
  constructor
  · rintro ⟨no,del⟩
    have high : ¬ Wide F (q+2) := fun h => no (.inl h)
    have after : ∀ a b, F a b → Wide (dropEdge F a b) (q+1) := by
      intro a b e
      rcases del a b e with h|h
      · exact shrink h
      · exact h.1
    by_cases h : Wide F (q+1)
    · have nb : ¬HasBridge F := fun br => no (.inr ⟨h,high,br⟩)
      refine .inr ⟨h,high,nb,?_⟩
      intro a b e
      rcases del a b e with d|d
      · exact False.elim (nb ⟨a,b,newBridge e high d⟩)
      · exact d.2.2
    · have ex : ∃ a b, F a b := by
        apply Classical.byContradiction
        intro ne
        exact high ⟨id,H.all,fun i j e => False.elim (ne ⟨i,j,e⟩),H.nd,
          fun _ _ _ _ eq => eq,hq⟩
      obtain ⟨a,b,e⟩ := ex
      exact .inl ⟨lostAtMostOne (after a b e),h,fun i j ij => newBridge ij h (after i j ij)⟩
  · rintro (⟨h,hi,forest⟩|⟨h,hi,nb,cuts⟩)
    · refine ⟨?_,?_⟩
      · rintro (a|a)
        · exact hi (shrink a)
        · exact hi a.1
      · intro a b e
        have wide := gainOne (forest a b e) h
        have no : ¬Wide (dropEdge F a b) (q+2) := fun w => hi (lostAtMostOne w)
        refine .inr ⟨wide,no,?_⟩
        have ex : ∃ i j, dropEdge F a b i j := by
          apply Classical.byContradiction
          intro ne
          exact no ⟨id,H.all,fun i j edge => False.elim (ne ⟨i,j,edge⟩),H.nd,
            fun _ _ _ _ eq => eq,hq⟩
        obtain ⟨i,j,ij⟩ := ex
        exact ⟨i,j,bridgeSurvives (forest i j ij.1) ij⟩
    · refine ⟨fun t => t.elim hi (fun a => nb a.2.2),?_⟩
      intro a b e
      by_cases w : Wide (dropEdge F a b) (q+2)
      · exact .inl w
      exact .inr ⟨monotone h a b,w,cuts a b e⟩


/- Upper bounds from forbidden pairs of neighbours. A pair is forbidden
   when adding just those two edges already creates a cycle. The
   hypotheses on pairs isolate the path-existence arguments of §3. -/
omit [DecidableEq V] in
theorem liftCycle {R B : Graph V} {n : Nat} (c : Cycle R n)
    (h : ∀ i j, R i j → B i j) : Nonempty (Cycle B n) :=
  ⟨⟨c.s,c.nd,c.len,c.next,c.prev,c.inside,c.inv,c.diff,
    fun i hi => h _ _ (c.edge i hi),c.cut⟩⟩

def Forbidden (G : Graph V) (n : Nat) (i j : V) :=
  Nonempty (Cycle (adjoin G [i,j]) n)

omit [DecidableEq V] in
theorem avoid {G : Graph V} {n : Nat} {l : List V}
    (h : ¬ Nonempty (Cycle (adjoin G l) n)) {i j : V} (hi : i ∈ l) (hj : j ∈ l)
    (bad : Forbidden G n i j) : False := by
  obtain ⟨c⟩ := bad
  apply h
  apply liftCycle c
  intro x y
  cases x <;> cases y <;> simp [adjoin] <;>
    rintro (rfl|rfl) <;> assumption

omit [DecidableEq V] in
theorem pick {P : V → Prop} (z : V)
    (uniq : ∀ i j, P i → P j → i ≠ j → False) : ∃ a, ∀ i, P i → i = a := by
  by_cases ex : ∃ i, P i
  · obtain ⟨a,ha⟩ := ex
    exact ⟨a,fun i hi => Classical.byContradiction (uniq i a hi ha)⟩
  exact ⟨z,fun i hi => False.elim (ex ⟨i,hi⟩)⟩

omit [DecidableEq V] in
theorem localCover {n s q m : Nat} (p : Split V q m) (z : V)
    {R B : Graph V} {r b : List V}
    (hr : ¬ Nonempty (Cycle (adjoin R r) n))
    (hb : ¬ Nonempty (Cycle (adjoin B b) s))
    (red : ∀ i j, i ∈ p.u → j ∈ p.u → i ≠ j → Forbidden R n i j)
    (blue : ∀ i j, i ∈ p.u → j ∈ p.u → i ≠ z → j ≠ z → i ≠ j → Forbidden B s i j) :
    ∃ a d, ∀ i, i ∈ r ++ b → i ∈ p.x ∨ i = a ∨ i = d ∨ (i = z ∧ i ∈ b) := by
  obtain ⟨a,ha⟩ := pick (P := fun i => i ∈ p.u ∧ i ∈ r) z (fun i j hi hj ne =>
    avoid hr hi.2 hj.2 (red i j hi.1 hj.1 ne))
  obtain ⟨d,hd⟩ := pick (P := fun i => i ∈ p.u ∧ i ≠ z ∧ i ∈ b) z (fun i j hi hj ne =>
    avoid hb hi.2.2 hj.2.2 (blue i j hi.1 hj.1 hi.2.1 hj.2.1 ne))
  refine ⟨a,d,?_⟩
  intro i hi
  by_cases u : i ∈ p.u
  · right
    rcases List.mem_append.mp hi with h|h
    · exact .inl (ha i ⟨u,h⟩)
    right
    by_cases e : i = z
    · exact .inr ⟨e,h⟩
    exact .inl (hd i ⟨u,e,h⟩)
  exact .inl ((p.mem _).mpr u)

theorem localUpper {n s q m : Nat} (p : Split V q m) (z : V)
    {R B : Graph V} {r b : List V} (nd : (r ++ b).Nodup)
    (hr : ¬ Nonempty (Cycle (adjoin R r) n))
    (hb : ¬ Nonempty (Cycle (adjoin B b) s))
    (red : ∀ i j, i ∈ p.u → j ∈ p.u → i ≠ j → Forbidden R n i j)
    (blue : ∀ i j, i ∈ p.u → j ∈ p.u → i ≠ z → j ≠ z → i ≠ j → Forbidden B s i j) :
    (r ++ b).length ≤ m+3 ∧
      ((r ++ b).length = m+3 → z ∈ b ∧ p.x ⊆ r ++ b) := by
  obtain ⟨a,d,cover⟩ := localCover p z hr hb red blue
  have sub : r ++ b ⊆ a :: d :: z :: p.x := by
    intro i hi
    simp only [List.mem_cons]
    rcases cover i hi with h|h|h|h
    · exact .inr (.inr (.inr h))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h.1))
  constructor
  · simpa only [List.length_cons,p.lx] using size_le nd sub
  intro eq
  constructor
  · apply Classical.byContradiction
    intro no
    have sub' : r ++ b ⊆ a :: d :: p.x := by
      intro i hi
      simp only [List.mem_cons]
      rcases cover i hi with h|h|h|⟨rfl,h⟩
      · exact .inr (.inr h)
      · exact .inl h
      · exact .inr (.inl h)
      · contradiction
    have h := size_le nd sub'
    simp only [List.length_cons,p.lx] at h
    omega
  · intro i hi
    apply Classical.byContradiction
    intro no
    have sub' : i :: (r ++ b) ⊆ a :: d :: z :: p.x := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · simp [hi]
      exact sub h
    have h := size_le (List.nodup_cons.mpr ⟨no,nd⟩) sub'
    simp only [List.length_cons,p.lx,eq] at h
    omega

-- Balanced case: forbidden red pairs across the cut and forbidden
-- blue pairs within each part imply the tight bound 2k.
theorem balancedUpper {n k : Nat} (p : Split V (2*k-1) (2*k-1)) (hk : 3 ≤ k) (z : V)
    {R B : Graph V} {r b : List V} (nd : (r ++ b).Nodup)
    (hr : ¬ Nonempty (Cycle (adjoin R r) n))
    (hb : ¬ Nonempty (Cycle (adjoin B b) (2*k)))
    (red : ∀ i j, i ∈ p.u → j ∈ p.x → Forbidden R n i j)
    (blue : ∀ i j, (i ∈ p.u ↔ j ∈ p.u) → i ≠ j → Forbidden B (2*k) i j) :
    (r ++ b).length ≤ 2*k := by
  by_cases h : ∃ i, i ∈ r ∧ i ∈ p.u
  · obtain ⟨i,hi,iu⟩ := h
    obtain ⟨a,ha⟩ := pick (P := fun j => j ∈ b ∧ j ∉ p.u) z (fun _ _ hj hl ne =>
      avoid hb hj.1 hl.1 (blue _ _ (iff_of_false hj.2 hl.2) ne))
    have sub : r ++ b ⊆ a :: p.u := by
      intro j hj
      by_cases ju : j ∈ p.u
      · exact List.mem_cons_of_mem _ ju
      rcases List.mem_append.mp hj with jr|jb
      · exact False.elim (avoid hr hi jr (red _ _ iu ((p.mem _).mpr ju)))
      exact List.mem_cons.mpr (.inl (ha j ⟨jb,ju⟩))
    have := size_le nd sub
    rw [List.length_cons,p.lu] at this;omega
  · obtain ⟨a,ha⟩ := pick (P := fun j => j ∈ b ∧ j ∈ p.u) z (fun _ _ hj hl ne =>
      avoid hb hj.1 hl.1 (blue _ _ (iff_of_true hj.2 hl.2) ne))
    have sub : r ++ b ⊆ a :: p.x := by
      intro j hj
      by_cases ju : j ∈ p.u
      · rcases List.mem_append.mp hj with jr|jb
        · exact False.elim (h ⟨j,jr,ju⟩)
        exact List.mem_cons.mpr (.inl (ha j ⟨jb,ju⟩))
      exact List.mem_cons_of_mem _ ((p.mem _).mpr ju)
    have := size_le nd sub
    rw [List.length_cons,p.lx] at this;omega


/- Equivalence with the ordinary single-orbit presentation of a simple
   cycle (length at least three). Injectivity holds on the support by
   the left inverse. A forward-closed nonempty subset is the whole orbit.
   In particular the cut field used above is redundant. -/
structure OrbitCycle (G : Graph V) (n : Nat) where
  s : List V
  nd : s.Nodup
  len : s.length = n
  next : V → V
  prev : V → V
  inside : ∀ x, x ∈ s → next x ∈ s
  inv : ∀ x, x ∈ s → prev (next x) = x
  diff : ∀ x, x ∈ s → next x ≠ prev x
  edge : ∀ x, x ∈ s → G x (next x)
  orbit : ∀ P : V → Prop, (∀ x, x ∈ s → P x → P (next x)) →
    ∀ x, x ∈ s → P x → ∀ y, y ∈ s → P y

omit [DecidableEq V] in
theorem orbitToCycle {G : Graph V} {n : Nat} (c : OrbitCycle G n) :
    Nonempty (Cycle G n) := by
  refine ⟨⟨c.s,c.nd,c.len,c.next,c.prev,c.inside,c.inv,c.diff,c.edge,?_⟩⟩
  intro a P step x hx xa px y hy ya
  by_cases hp : P (c.prev a)
  · apply Classical.byContradiction
    intro no
    let Q := fun t => t ≠ a ∧ ¬ P t
    have closed : ∀ t, t ∈ c.s → Q t → Q (c.next t) := by
      intro t ht h
      have ne : c.next t ≠ a := by
        intro e
        have i := c.inv t ht
        rw [e] at i
        exact h.2 (i ▸ hp)
      exact ⟨ne,fun h' => h.2 ((step t ht h.1 ne).mpr h')⟩
    exact (c.orbit Q closed y hy ⟨ya,no⟩ x hx).2 px
  · let Q := fun t => t ≠ a ∧ P t
    have closed : ∀ t, t ∈ c.s → Q t → Q (c.next t) := by
      intro t ht h
      have ne : c.next t ≠ a := by
        intro e
        have i := c.inv t ht
        rw [e] at i
        exact hp (i.symm ▸ h.2)
      exact ⟨ne,(step t ht h.1 ne).mp h.2⟩
    exact (c.orbit Q closed x hx ⟨xa,px⟩ y hy).2

theorem orbitIff {G : Graph V} {n : Nat} :
    Nonempty (OrbitCycle G n) ↔ Nonempty (Cycle G n) := by
  constructor
  · rintro ⟨c⟩;exact orbitToCycle c
  rintro ⟨c⟩
  refine ⟨⟨c.s,c.nd,c.len,c.next,c.prev,c.inside,c.inv,c.diff,c.edge,?_⟩⟩
  intro P closed x hx px y hy
  classical
  let l := c.s.filter (fun t => decide (P t))
  have back : ∀ t, t ∈ c.s → P (c.next t) → P t := by
    intro t ht pn
    apply Classical.byContradiction
    intro no
    have hn : c.next t ∈ l := List.mem_filter.mpr ⟨c.inside t ht,decide_eq_true pn⟩
    have le : l.length ≤ (l.erase (c.next t)).length := by
      apply injection (c.nd.sublist List.filter_sublist) c.next
      · intro i hi j hj e
        exact (c.inv _ (List.mem_filter.mp hi).1).symm.trans
          ((congrArg c.prev e).trans (c.inv _ (List.mem_filter.mp hj).1))
      · intro i hi
        obtain ⟨is,ip⟩ := List.mem_filter.mp hi
        have pi := of_decide_eq_true ip
        have ne : c.next i ≠ c.next t := by
          intro e
          have it := (c.inv _ is).symm.trans ((congrArg c.prev e).trans (c.inv _ ht))
          exact no (it ▸ pi)
        exact (List.mem_erase_of_ne ne).mpr
          (List.mem_filter.mpr ⟨c.inside _ is,decide_eq_true (closed _ is pi)⟩)
    rw [List.length_erase_of_mem hn] at le
    have := List.length_pos_of_mem hn
    omega
  have same := oneCross c P x x (fun i hi => .inl ⟨closed i hi,back i hi⟩)
  exact (same x hx y hy).mp px


/- Exact maxima for the balanced and small-support constructions under
   the respective pair hypotheses on all admissible old templates.
   These hypotheses are explicit inputs, not postulates. -/
def Maximum (F : Graph V) (n s d : Nat) :=
  Attains F n s d ∧ ∀ t, Attains F n s t → t ≤ d

def Old (F R B : Graph V) :=
  Simple R ∧ Simple B ∧ (∀ i j, i ≠ j → R i j ∨ B i j) ∧
  (∀ i j, F i j ↔ R i j ∧ B i j)

def PairBounds (R B : Graph V) (n k : Nat) :=
  ∃ (p : Split V (n-1) (k-1)) (z : V),
    (∀ i j, i ∈ p.u → j ∈ p.u → i ≠ j → Forbidden R n i j) ∧
    (∀ i j, i ∈ p.u → j ∈ p.u → i ≠ z → j ≠ z → i ≠ j → Forbidden B (2*k) i j)

def BalancedPairs (R B : Graph V) (n k : Nat) :=
  ∃ p : Split V (2*k-1) (2*k-1),
    (∀ i j, i ∈ p.u → j ∈ p.x → Forbidden R n i j) ∧
    (∀ i j, (i ∈ p.u ↔ j ∈ p.u) → i ≠ j → Forbidden B (2*k) i j)

-- The empty star is safe whenever some extension is safe.
omit [DecidableEq V] in
theorem emptyStar {G : Graph V} {l : List V} {n : Nat}
    (h : ¬ Nonempty (Cycle (adjoin G l) n)) : ¬ Nonempty (Cycle (adjoin G []) n) := by
  rintro ⟨c⟩
  apply h
  apply liftCycle c
  intro i j
  cases i <;> cases j <;> simp [adjoin]

def PairInput (F : Graph V) (n k : Nat) (P : Graph V → Graph V → Prop) :=
  ∀ R B, Old F R B → ¬Nonempty (Cycle (adjoin R []) n) →
    ¬Nonempty (Cycle (adjoin B []) (2*k)) → P R B

theorem topMaximum {F : Graph V} (H : Host V) (sf : Simple F)
    {n k : Nat} (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = n-1 + (k-1))
    (h : SmallSupport F (n-1))
    (paths : PairInput F n k (fun R B => PairBounds R B n k ∨ (n = 2*k ∧ PairBounds B R n k))) :
    Maximum F n (2*k) (k+2) := by
  refine ⟨topStar H sf hk hn order h,?_⟩
  rintro t ⟨R,B,r,b,sr,sb,co,ex,nd,len,hr,hb⟩
  rcases paths R B ⟨sr,sb,co,ex⟩ (emptyStar hr) (emptyStar hb) with
    ⟨p,z,red,blue⟩|⟨e,p,z,red,blue⟩
  · have le := (localUpper p z nd hr hb red blue).1
    omega
  · have rev : (b ++ r).Nodup := by
      obtain ⟨nr,nb,dis⟩ := List.pairwise_append.mp nd
      exact List.pairwise_append.mpr ⟨nb,nr,fun i hi j hj => Ne.symm (dis j hj i hi)⟩
    subst n
    have le := (localUpper p z rev hb hr red blue).1
    rw [List.length_append] at len le
    omega

theorem balancedMaximum {F : Graph V} (sf : Simple F) {n k : Nat}
    (odd : n % 2 = 1) (hk : 3 ≤ k) (p : Split V (2*k-1) (2*k-1))
    (a b : V) (ua : a ∈ p.u) (xb : b ∈ p.x)
    (wild : ∀ i j, F i j → Pair a b i j)
    (paths : PairInput F n k (fun R B => BalancedPairs R B n k ∨ PairBounds R B n k)) :
    Maximum F n (2*k) (2*k) := by
  refine ⟨balancedStar sf odd hk p a b ua xb wild,?_⟩
  rintro t ⟨R,B,r,l,sr,sb,co,ex,nd,len,hr,hb⟩
  rcases paths R B ⟨sr,sb,co,ex⟩ (emptyStar hr) (emptyStar hb) with
    ⟨part,red,blue⟩|⟨part,z,red,blue⟩
  · rw [← len]
    exact balancedUpper part hk a nd hr hb red blue
  · have le := (localUpper part z nd hr hb red blue).1
    omega

/- Table 1. These are exact kernel reductions of the recurrences in
   Section 5.1, separate from the graph-theoretic results above.
   The combinatorial derivation of the recurrences is in the paper. -/
namespace Table
def choose (a b : Nat) : Nat :=
  if b > a then 0 else
    (List.range b).foldl (fun v i => v * (a-i) / (i+1)) 1
def sum (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum
def total (j : Nat) := 2 ^ (choose j 2)
def extend (seed : Nat) (n : Nat) (step : Nat → List Nat → Nat) :=
  (List.range n).foldl (fun l i => l ++ [step (i+1) l]) [seed]
def connected (n : Nat) := extend 0 n fun j c =>
  total j - sum (j-1) (fun i => choose (j-1) i * c[i+1]! * total (j-1-i))
def support (n : Nat) := extend 1 n fun j s =>
  total j - sum j (fun i => choose j i * s[i]!)
def branch (c : List Nat) (a t : Nat) :=
  (extend 1 t fun j p => sum j fun i =>
    choose (j-1) i * a * (i+1) * c[i+1]! * p[j-1-i]!)[t]!
def blocks (n : Nat) (c : List Nat) := extend 0 n fun j b =>
  c[j]! - sum (j-1) (fun i => choose (j-1) i * b[i+1]! * branch c (i+1) (j-1-i))
def byRank (N k : Nat) (w : List Nat) : List Nat :=
  let base := 1 :: List.replicate k 0
  let rows := (List.range N).foldl (fun (rows : List (List Nat)) t =>
    rows ++ [(List.range (k+1)).map fun r =>
      sum (min t r + 1) fun i => choose t i * w[i+1]! * (rows[t-i]!)[r-i]!]) [base]
  rows[N]!
def spectrum (n k : Nat) : List Nat :=
  let m := k-1
  let N := if n%2 = 1 then max (4*k-2) (n+k-2) else n+k-2
  let c := connected (k+1)
  let b := blocks (k+1) c
  let s := support m
  let g := byRank N k c
  let low := sum k fun i => g[i]!
  let mid := g[k]! - (byRank N k b)[k]!
  let top := sum (m+1) fun i => choose N i * s[i]!
  let term := fun i => choose (k+1) (i+1) * (k-i)^(i+1) * c[k-i]!
  let leaf := (sum k fun i => if i%2 = 0 then term i else 0) -
              (sum k fun i => if i%2 = 1 then term i else 0)
  let A := choose N (k+1)*leaf + choose N (k+2)*choose (k+2) 2*c[k]!
  let P := if m=2 then 0 else 3*choose (m+3) 3*c[m]! - (if m=3 then 90 else 0)
  let D := if m=2 then 15 else 3*choose (m+4) 4*c[m]!
  let S := A + choose N (m+3)*P + choose N (m+4)*D
  let Z := 1 + choose N 2
  -- Entries correspond to degrees k, k+1, k+2 and 2k, respectively.
  if n%2=1 ∧ n<3*k then [0,0,0,Z]
  else
    let t := if n%2=1 ∧ n=3*k then Z else 0
    [mid-S,low-top+S,top-t,t]
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
theorem row01 : spectrum 6 3 = [0,2170,22,0] := by decide +kernel
theorem row02 : spectrum 7 3 = [0,0,0,46] := by decide +kernel
theorem row03 : spectrum 8 3 = [0,10542,37,0] := by decide +kernel
theorem row04 : spectrum 9 3 = [0,20220,0,46] := by decide +kernel
theorem row05 : spectrum 10 3 = [0,36300,56,0] := by decide +kernel
theorem row06 : spectrum 11 3 = [0,61765,67,0] := by decide +kernel
theorem row07 : spectrum 8 4 = [4725,343140,526,0] := by decide +kernel
theorem row08 : spectrum 10 4 = [51975,1439955,947,0] := by decide +kernel
theorem row09 : spectrum 9 4 = [0,0,0,92] := by decide +kernel
theorem row10 : spectrum 11 4 = [0,0,0,92] := by decide +kernel
theorem row11 : spectrum 12 4 = [315315,4720716,1548,0] := by decide +kernel
theorem row12 : spectrum 10 5 = [11475750,71606535,30538,0] := by decide +kernel
end Table

end A5
#print axioms A5.balancedUpper
#print axioms A5.localUpper
#print axioms A5.orbitIff
#print axioms A5.balancedMaximum
#print axioms A5.topMaximum
#print axioms A5.rankCriterion
#print axioms A5.rootedIff
#print axioms A5.feasibleOfRank
#print axioms A5.typeIIrank
#print axioms A5.typeIIIrank
#print axioms A5.rankStar
#print axioms A5.lowStar
#print axioms A5.topStar
#print axioms A5.specialStar
#print axioms A5.balancedStar
#print axioms A5.minimalCriterion
#print axioms A5.Table.row01
#print axioms A5.Table.row02
#print axioms A5.Table.row03
#print axioms A5.Table.row04
#print axioms A5.Table.row05
#print axioms A5.Table.row06
#print axioms A5.Table.row07
#print axioms A5.Table.row08
#print axioms A5.Table.row09
#print axioms A5.Table.row10
#print axioms A5.Table.row11
#print axioms A5.Table.row12

/-! ## Paths -/
namespace A5
variable {V : Type} [DecidableEq V]
set_option linter.unusedSectionVars false
set_option grind.warning false
set_option maxHeartbeats 1200000

/-- Edges along a list of internal vertices between prescribed endpoints. -/
def Chain (G : Graph V) (a : V) : List V → V → Prop
  | [], b => G a b
  | x::xs, b => G a x ∧ Chain G x xs b

theorem successor {G : Graph V} {a b : V} {l : List V}
    (nd : (a::l).Nodup) (h : Chain G a l b) :
    ∃ f : V → V, (a::l).map f = l ++ [b] ∧
      ∀ x, x ∈ a::l → G x (f x) := by
  induction l generalizing a with
  | nil => exact ⟨fun _ => b,rfl,by simpa [Chain] using h⟩
  | cons x xs ih =>
    obtain ⟨na,nn⟩ := List.nodup_cons.mp nd
    obtain ⟨ax,rest⟩ := (show G a x ∧ Chain G x xs b from h)
    obtain ⟨g,eq,ed⟩ := ih nn rest
    let f := fun y => if y = a then x else g y
    have fe : ∀ y, y ∈ x::xs → f y = g y := by
      intro y hy
      exact if_neg (by rintro rfl; contradiction)
    refine ⟨f,?_,?_⟩
    · rw [List.map_cons,List.map_inj_left.mpr fe,eq]
      simp [f]
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simpa [f] using ax
    rw [fe y hy]
    exact ed y hy

theorem propagate {f : V → V} {a b : V} {l : List V}
    (eq : (a::l).map f = l ++ [b]) (P : V → Prop)
    (step : ∀ x, x ∈ a::l → P x → P (f x)) :
    (P a → ∀ y, y ∈ a::l → P y) ∧ (∀ x, x ∈ a::l → P x → P b) := by
  induction l generalizing a with
  | nil =>
    simp at eq
    simpa [eq] using (show P a → P b from by rw [←eq]; exact step _ (by simp))
  | cons x xs ih =>
    simp only [List.map_cons,List.cons_append,List.cons.injEq] at eq
    have ax : P a → P x := eq.1 ▸ step a (by simp)
    have tail := ih (a := x) (by simpa using eq.2)
      (fun y hy => step y (List.mem_cons_of_mem _ hy))
    constructor
    · intro ha y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ha
      exact tail.1 (ax ha) _ hy
    intro y hy py
    rcases List.mem_cons.mp hy with rfl|hy
    · exact tail.2 _ (by simp) (ax py)
    exact tail.2 _ hy py

theorem closeChain {G : Graph V} {a : V} {l : List V} {n : Nat}
    (nd : (a::l).Nodup) (len : (a::l).length = n) (big : 3 ≤ n)
    (h : Chain G a l a) : Nonempty (Cycle G n) := by
  classical
  obtain ⟨f,eq,edges⟩ := successor nd h
  have nd' : ((a::l).map f).Nodup := by
    rw [eq]
    obtain ⟨na,nn⟩ := List.nodup_cons.mp nd
    exact List.pairwise_append.mpr ⟨nn,by simp,by
      intro i hi j hj; simp at hj; subst j; rintro rfl; contradiction⟩
  have inj : Sep f (a::l) := by
    intro i hi j hj e
    by_cases ne : i = j
    · exact ne
    have u := List.pairwise_map.mp nd'
    exact List.Pairwise.forall_of_forall_of_flip (R := fun i j => f i = f j → i = j)
      (fun _ _ _ => rfl) (u.imp (fun h t => False.elim (h t)))
      (u.imp (fun h t => False.elim (h t.symm))) hi hj e
  let g := fun y => if t : ∃ x, x ∈ a::l ∧ f x = y then Classical.choose t else a
  have inv : ∀ x, x ∈ a::l → g (f x) = x := by
    intro x hx
    have t : ∃ i, i ∈ a::l ∧ f i = f x := ⟨x,hx,rfl⟩
    simp only [g,dif_pos t]
    exact inj _ (Classical.choose_spec t).1 _ hx (Classical.choose_spec t).2
  have inside : ∀ x, x ∈ a::l → f x ∈ a::l := by
    intro x hx
    have y := List.mem_map_of_mem (f := f) hx
    rw [eq] at y
    simpa [or_comm] using y
  have orb : ∀ P : V → Prop, (∀ x, x ∈ a::l → P x → P (f x)) →
      ∀ x, x ∈ a::l → P x → ∀ y, y ∈ a::l → P y :=
    fun P step i hi pi => (propagate eq P step).1 ((propagate eq P step).2 _ hi pi)
  refine orbitToCycle ⟨a::l,nd,len,f,g,inside,inv,?_,edges,orb⟩
  intro x hx e
  have two : f (f x) = x := by
    have all : ∀ y, y ∈ a::l → ∃ z, z ∈ a::l ∧ f z = y := by
      intro y hy
      have m : y ∈ (a::l).map f := by rw [eq]; simpa [or_comm] using hy
      exact List.mem_map.mp m
    obtain ⟨z,hz,ez⟩ := all _ hx
    rw [←ez,inv z hz] at e
    rw [ez] at e
    rw [e,ez]
  have le := size_le nd (w := [x,f x]) (orb (fun y => y ∈ [x,f x]) (by
    intro y _ hy
    simp at hy
    rcases hy with rfl|h'
    · simp
    simp [h',two]) x hx (by simp))
  simp only [List.length_cons,List.length_nil] at le len
  omega

theorem closeStar {G : Graph V} {a b : V} {l r : List V} {n : Nat}
    (nd : (a::b::l).Nodup) (len : l.length + 3 = n)
    (ha : a ∈ r) (hb : b ∈ r) (h : Chain G a l b) :
    Nonempty (Cycle (adjoin G r) n) := by
  have tail : Chain (adjoin G r) (some a) (l.map some ++ [some b]) none := by
    clear nd len ha
    induction l generalizing a with
    | nil => exact ⟨h,hb⟩
    | cons x xs ih => exact ⟨(show _ ∧ _ from h).1,ih (show _ ∧ _ from h).2⟩
  apply closeChain (a := none) (l := some a :: (l.map some ++ [some b])) _ _ (by omega)
  · exact ⟨ha,tail⟩
  · obtain ⟨na,nn⟩ := List.nodup_cons.mp nd
    obtain ⟨nb,nl⟩ := List.nodup_cons.mp nn
    simp at na
    have nm : (l.map some).Nodup := List.pairwise_map.mpr
      (nl.imp (by simp))
    simp only [List.nodup_cons]
    refine ⟨by simp,by simp [na],List.pairwise_append.mpr ⟨nm,by simp,?_⟩⟩
    intro i hi j hj
    simp at hj
    subst j
    rintro rfl
    simp [nb] at hi
  · simp; omega

theorem fresh {u bans : List V} (nd : u.Nodup) (lt : bans.length < u.length) :
    ∃ x, x ∈ u ∧ x ∉ bans := by
  apply Classical.byContradiction
  intro no
  exact Nat.not_le.mpr lt (size_le nd (w := bans) (by
    intro x hx
    exact Classical.byContradiction (fun h => no ⟨x,hx,h⟩)))

theorem cliqueChain {G : Graph V} {a b : V} {l : List V}
    (nd : (a::b::l).Nodup)
    (edges : ∀ i j, i ∈ a::b::l → j ∈ a::b::l → i ≠ j →
      ¬ Pair a b i j ∨ l = [] → G i j) : Chain G a l b := by
  induction l generalizing a with
  | nil => exact edges a b (by simp) (by simp) (by simpa using nd) (.inr rfl)
  | cons x xs ih =>
    simp only [List.nodup_cons,List.mem_cons] at nd
    refine ⟨edges a x (by simp) (by simp) (by grind) (.inl (by unfold Pair; grind)),?_⟩
    apply ih
    · simp only [List.nodup_cons,List.mem_cons]; grind
    intro i j hi hj ne _
    apply edges i j (by simp at *; grind) (by simp at *; grind) ne
    left
    simp only [List.mem_cons] at *
    unfold Pair
    grind

/-- Insert a vertex in a gap. Each excluded neighbour can spoil at most two gaps. -/
theorem insertChain {G : Graph V} {a b z : V} {l : List V} (bad : List V)
    (nd : (a::b::l).Nodup) (h : Chain G a l b)
    (enough : 2*bad.length ≤ l.length)
    (edges : ∀ i, i ∈ a::b::l → i ∉ bad → G i z ∧ G z i) :
    ∃ w, Chain G a w b ∧ (∀ i, i ∈ w ↔ i = z ∨ i ∈ l) ∧
      w.length = l.length + 1 ∧ (z ∉ l → w.Nodup) := by
  match l with
  | [] =>
    have emp : bad = [] := List.eq_nil_of_length_eq_zero (by simp at enough; omega)
    subst bad
    exact ⟨[z],⟨(edges a (by simp) (by simp)).1,(edges b (by simp) (by simp)).2⟩,
      by simp,rfl,by simp⟩
  | [x] =>
    have emp : bad = [] := List.eq_nil_of_length_eq_zero (by simp at enough; omega)
    subst bad
    exact ⟨[z,x],⟨(edges a (by simp) (by simp)).1,(edges x (by simp) (by simp)).2,
      (show _ ∧ _ from h).2⟩,by simp,rfl,by simp⟩
  | a'::x::xs =>
    obtain ⟨ax,xx,t⟩ := (show G a a' ∧ G a' x ∧ Chain G x xs b from h)
    simp only [List.nodup_cons,List.mem_cons] at nd
    by_cases ok : a ∉ bad ∧ a' ∉ bad
    · refine ⟨z::a'::x::xs,⟨(edges a (by simp) ok.1).1,(edges a' (by simp) ok.2).2,xx,t⟩,
        by simp,rfl,?_⟩
      simp only [List.nodup_cons,List.mem_cons]; grind
    obtain ⟨d,hd,dm⟩ : ∃ d, (d = a ∨ d = a') ∧ d ∈ bad := by
      by_cases ha : a ∈ bad
      · exact ⟨a,.inl rfl,ha⟩
      exact ⟨a',.inr rfl,Classical.byContradiction (fun e => ok ⟨ha,e⟩)⟩
    obtain ⟨w,hw,mem,len,nw⟩ := insertChain (a := x) (b := b) (z := z) (l := xs) (bad.erase d)
      (by simp only [List.nodup_cons,List.mem_cons]; grind) t
      (by rw [List.length_erase_of_mem dm]; simp at enough; omega) (by
        intro i hi ni
        simp only [List.mem_cons] at hi
        apply edges i (by simp only [List.mem_cons]; grind)
        exact fun m => ni ((List.mem_erase_of_ne (by grind : i ≠ d)).mpr m))
    refine ⟨a'::x::w,⟨ax,xx,hw⟩,?_,by simp [len],?_⟩
    · intro i; simp only [List.mem_cons,mem]; grind
    intro nz
    simp only [List.nodup_cons,List.mem_cons,mem]
    simp only [List.mem_cons] at nz
    have := nw (by grind)
    grind

def Fault (es : List (V × V)) (i j : V) :=
  ∃ e, e ∈ es ∧ Pair e.1 e.2 i j

theorem faultHead {es : List (V × V)} {c d i j : V}
    (h : Fault ((c,d)::es) i j) : Pair c d i j ∨ Fault es i j := by
  obtain ⟨e,he,p⟩ := h
  rcases List.mem_cons.mp he with rfl|he
  · exact .inl p
  exact .inr ⟨_,he,p⟩

def opposite (z : V) (e : V × V) := if z = e.1 then e.2 else e.1

theorem badMem {es : List (V × V)} {z i : V}
    (h : Fault es z i ∨ Fault es i z) : i ∈ es.map (opposite z) := by
  rcases h with ⟨e,he,p⟩|⟨e,he,p⟩ <;>
    exact List.mem_map.mpr ⟨e,he,by unfold opposite; unfold Pair at p; grind⟩

/-- Fixed-end Hamilton path. One fault needs order five, two need order seven. -/
theorem densePath {G : Graph V} {a b : V} {l : List V} (es : List (V × V))
    (nd : (a::b::l).Nodup) (big : 2*es.length+1 ≤ l.length)
    (miss : ∀ i j, i ∈ a::b::l → j ∈ a::b::l → i ≠ j → ¬Pair a b i j →
      ¬G i j → Fault es i j) :
    ∃ w, Chain G a w b ∧ (a::b::w).Nodup ∧ w.length = l.length ∧ w ⊆ l := by
  induction es generalizing l with
  | nil =>
    refine ⟨l,cliqueChain nd ?_,nd,rfl,fun _ h => h⟩
    intro i j hi hj ne h
    apply Classical.byContradiction
    intro no
    obtain ⟨e,he,_⟩ := miss i j hi hj ne (h.resolve_right (by rintro rfl; simp at big)) no
    simp at he
  | cons e es ih =>
    obtain ⟨c,d⟩ := e
    simp only [List.length_cons] at big
    by_cases use : ∃ z, z ∈ l ∧ (z = c ∨ z = d)
    · obtain ⟨z,hz,ze⟩ := use
      obtain ⟨na,nn⟩ := List.nodup_cons.mp nd
      obtain ⟨nb,nl⟩ := List.nodup_cons.mp nn
      simp only [List.mem_cons] at na
      have le := List.length_erase_of_mem hz
      have sub : ∀ i, i ∈ a::b::l.erase z → i ∈ a::b::l ∧ i ≠ z := by
        intro i hi
        simp only [List.mem_cons,nl.mem_erase_iff] at *
        grind
      obtain ⟨w,hw,nw,lw,sw⟩ := ih (l := l.erase z)
        (by simp only [List.nodup_cons,List.mem_cons,nl.mem_erase_iff]; exact
              ⟨by grind,by grind,nl.erase _⟩) (by omega) (by
          intro i j hi hj ne ab no
          have si := sub i hi
          have sj := sub j hj
          exact (faultHead (miss i j si.1 sj.1 ne ab no)).resolve_left (by unfold Pair; grind))
      have sw' : ∀ i, i ∈ a::b::w → i ∈ a::b::l ∧ i ≠ z := by
        intro i hi
        apply sub
        simp only [List.mem_cons] at *
        exact hi.imp_right (fun t => t.imp_right fun u => sw u)
      have zv : z ∈ a::b::l := by simp [hz]
      obtain ⟨v,hv,mv,lv,nv⟩ := insertChain (z := z)
        (((c,d)::es).map (opposite z)) nw hw (by simp; omega) (by
          intro i hi ni
          obtain ⟨im,iz⟩ := sw' i hi
          constructor
          · exact Classical.byContradiction (fun no => ni (badMem (.inr
              (miss i z im zv iz (by unfold Pair; grind) no))))
          exact Classical.byContradiction (fun no => ni (badMem (.inl
            (miss z i zv im (Ne.symm iz) (by unfold Pair; grind) no)))))
      have inc : v ⊆ l := by
        intro i hi
        rcases (mv i).mp hi with rfl|h
        · exact hz
        exact List.mem_of_mem_erase (sw h)
      refine ⟨v,hv,?_,by omega,inc⟩
      exact List.nodup_cons.mpr ⟨fun h => na ((List.mem_cons.mp h).imp_right fun t => inc t),
        List.nodup_cons.mpr ⟨fun h => nb (inc h),nv (fun h => nl.not_mem_erase (sw h))⟩⟩
    apply ih nd (by omega)
    intro i j hi hj ne ab no
    apply (faultHead (miss i j hi hj ne ab no)).resolve_left
    intro pair
    have nc : c ∉ l := fun h => use ⟨c,h,.inl rfl⟩
    have nd' : d ∉ l := fun h => use ⟨d,h,.inr rfl⟩
    simp only [List.mem_cons] at hi hj
    unfold Pair at *
    grind

theorem interiors {a b : V} {u : List V} (nd : u.Nodup) (ha : a ∈ u)
    (hb : b ∈ u) (ne : a ≠ b) :
    ∃ l, (a::b::l).Nodup ∧ l.length+2 = u.length ∧ (a::b::l) ⊆ u := by
  have hb' := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  refine ⟨(u.erase a).erase b,?_,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,(nd.erase a).mem_erase_iff,nd.mem_erase_iff]
    exact ⟨by grind,by grind,(nd.erase _).erase _⟩
  · rw [List.length_erase_of_mem hb',List.length_erase_of_mem ha]
    have := List.length_pos_of_mem hb'
    have := List.length_erase_of_mem ha
    omega
  · intro i hi
    simp only [List.mem_cons,(nd.erase a).mem_erase_iff,nd.mem_erase_iff] at hi
    grind

def Dense (G : Graph V) (u : List V) :=
  ∃ es : List (V × V), 2*es.length+3 ≤ u.length ∧
    ∀ i j, i ∈ u → j ∈ u → i ≠ j → ¬G i j → Fault es i j

theorem denseForbidden {G : Graph V} {u : List V} {a b : V} {n : Nat}
    (nd : u.Nodup) (len : u.length+1 = n) (d : Dense G u)
    (ha : a ∈ u) (hb : b ∈ u) (ne : a ≠ b) : Forbidden G n a b := by
  obtain ⟨es,big,miss⟩ := d
  obtain ⟨l,nl,ll,sub⟩ := interiors nd ha hb ne
  obtain ⟨w,h,nw,lw,_⟩ := densePath (G := G) es nl (by omega)
    (fun i j hi hj ij _ => miss _ _ (sub hi) (sub hj) ij)
  exact closeStar nw (by omega) (by simp) (by simp) h
end A5

/-! ## Gaps -/
namespace A5
variable {V : Type} [DecidableEq V]
set_option linter.unusedSectionVars false
set_option grind.warning false
set_option maxHeartbeats 1500000

theorem chainAdd {G : Graph V} {a x b : V} {l w : List V}
    (h : Chain G a l x) (t : Chain G x w b) : Chain G a (l ++ x::w) b := by
  induction l generalizing a with
  | nil => exact ⟨h,t⟩
  | cons i is ih =>
    obtain ⟨e,h⟩ := (show G a i ∧ Chain G i is x from h)
    exact ⟨e,ih h⟩

/-- Each consecutive pair of outside vertices excludes at most D fillers. -/
def Gaps (G : Graph V) (u X : List V) (D : Nat) :=
  ∀ x y, x ∈ X → y ∈ X → x ≠ y →
    ∃ bad : List V, bad.length ≤ D ∧ ∀ i, i ∈ u → i ∉ bad → G x i ∧ G i y

theorem weave {G : Graph V} {u X : List V} {D : Nat}
    (gap : Gaps G u X D) (nd : u.Nodup) (dis : ∀ x, x ∈ X → x ∉ u)
    {x y : V} {xs : List V} (nx : (x::y::xs).Nodup) (sub : (x::y::xs) ⊆ X)
    (ban : List V) (room : xs.length + 1 + ban.length + D ≤ u.length) :
    ∃ w, Chain G x w y ∧ w.Nodup ∧ w.length = 2*xs.length+1 ∧
      ∀ i, i ∈ w → i ∈ xs ∨ (i ∈ u ∧ i ∉ ban) := by
  induction xs generalizing x ban with
  | nil =>
    obtain ⟨bad,le,e⟩ := gap x y (sub (by simp)) (sub (by simp)) (by simpa using nx)
    obtain ⟨i,mi,ni⟩ := fresh (bans := ban ++ bad) nd (by rw [List.length_append]; omega)
    simp only [List.mem_append,not_or] at ni
    exact ⟨[i],e i mi ni.2,by simp,rfl,by simpa using And.intro mi ni.1⟩
  | cons t ts ih =>
    simp only [List.nodup_cons,List.mem_cons] at nx
    obtain ⟨bad,le,e⟩ := gap x t (sub (by simp)) (sub (by simp)) (by grind)
    obtain ⟨i,mi,ni⟩ := fresh (bans := ban ++ bad) nd (by rw [List.length_append]; omega)
    simp only [List.mem_append,not_or] at ni
    have mt := sub (show t ∈ x::y::t::ts by simp)
    have nt := dis _ mt
    have st : (t::y::ts) ⊆ X := by
      intro j hj; apply sub; simp only [List.mem_cons] at *; grind
    obtain ⟨w,hw,nw,lw,sw⟩ := ih (x := t)
      (by simp only [List.nodup_cons,List.mem_cons]; grind) st (i::ban)
      (by simp at room ⊢; omega)
    have ti : t ≠ i := by rintro rfl; contradiction
    have it : i ∉ ts := fun h => dis i (st (by simp [h])) mi
    obtain ⟨xi,it'⟩ := e i mi ni.2
    refine ⟨i::t::w,⟨xi,it',hw⟩,?_,by simp; omega,?_⟩
    · have iw : i ∉ w := by
        intro h
        rcases sw i h with a|a
        · contradiction
        exact a.2 (by simp)
      have tw : t ∉ w := by
        intro h
        rcases sw t h with a|a
        · grind
        exact nt a.1
      simp [Ne.symm ti,iw,tw,nw]
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact .inr ⟨mi,ni.1⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact .inl (by simp)
    rcases sw j h with a|⟨m,n⟩
    · exact .inl (by simp [a])
    exact .inr ⟨m,fun z => n (List.mem_cons_of_mem _ z)⟩

def Cross (G : Graph V) (u X : List V) :=
  ∀ x, x ∈ X → ∀ i j, i ∈ u → j ∈ u → i ≠ j → G x i ∨ G x j

def Access (G : Graph V) (X : List V) (a : V) := ∃ x, x ∈ X ∧ G x a

theorem gapTwo {G : Graph V} {u X : List V} (sg : Simple G) (cr : Cross G u X) :
    Gaps G u X 2 := by
  intro x y hx hy _
  have single : ∀ t, t ∈ X → ∃ z, ∀ i, i ∈ u ∧ ¬G t i → i = z := by
    intro t ht
    exact pick t (fun i j hi hj ne => (cr t ht i j hi.1 hj.1 ne).elim hi.2 hj.2)
  obtain ⟨c,hc⟩ := single x hx
  obtain ⟨d,hd⟩ := single y hy
  refine ⟨[c,d],by simp,?_⟩
  intro i mi ni
  simp at ni
  exact ⟨Classical.byContradiction (fun no => ni.1 (hc i ⟨mi,no⟩)),
    sg.2 _ _ (Classical.byContradiction (fun no => ni.2 (hd i ⟨mi,no⟩)))⟩

theorem anchors {G : Graph V} {u X : List V} (cr : Cross G u X)
    (nd : X.Nodup) (big : 2 ≤ X.length) {a b : V}
    (ha : a ∈ u) (hb : b ∈ u) (ab : a ≠ b)
    (aa : Access G X a) (bb : Access G X b) :
    ∃ x y, x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ G x a ∧ G y b := by
  obtain ⟨x,hx,ax⟩ := aa
  obtain ⟨y,hy,by'⟩ := bb
  by_cases ne : x = y
  · subst y
    obtain ⟨t,ht,nt⟩ := fresh (bans := [x]) nd (by simp; omega)
    simp at nt
    rcases cr t ht a b ha hb ab with e|e
    · exact ⟨t,x,ht,hx,nt,e,by'⟩
    exact ⟨x,t,hx,ht,Ne.symm nt,ax,e⟩
  exact ⟨x,y,hx,hy,ne,ax,by'⟩

theorem crossForbidden {G : Graph V} {q m : Nat} (p : Split V q m)
    (sg : Simple G) (cr : Cross G p.u p.x) (big : 2 ≤ m) (room : m+3 ≤ q)
    {a b : V} (ha : a ∈ p.u) (hb : b ∈ p.u) (ab : a ≠ b)
    (aa : Access G p.x a) (bb : Access G p.x b) :
    Forbidden G (2*m+2) a b := by
  obtain ⟨x,y,hx,hy,ne,ax,yb⟩ := anchors cr p.nx (by rw [p.lx]; omega) ha hb ab aa bb
  obtain ⟨xs,nx,lx,sub⟩ := interiors p.nx hx hy ne
  have dis := fun i => (p.mem i).mp
  obtain ⟨w,hw,nw,lw,sw⟩ := weave (gapTwo sg cr) p.nu dis nx sub [a,b]
    (by rw [p.lu]; have := p.lx; simp; omega)
  have nx' := dis x hx
  have ny' := dis y hy
  have avoid : ∀ i, i ∈ w → i ≠ a ∧ i ≠ b ∧ i ≠ x ∧ i ≠ y := by
    intro i hi
    rcases sw i hi with h|⟨h,t⟩
    · have := dis i (sub (by simp [h]))
      simp at nx
      grind
    simp at t
    grind
  have nd : (a::b::x::(w ++ [y])).Nodup := by
    have last : (w ++ [y]).Nodup := List.pairwise_append.mpr
      ⟨nw,by simp,by intro i hi j hj; simp at hj; subst j; exact (avoid i hi).2.2.2⟩
    simp [last]
    grind
  have endpath : Chain G x (w ++ [y]) b := chainAdd hw (w := []) yb
  exact closeStar nd (by simp; have := p.lx; omega) (by simp) (by simp) ⟨sg.2 _ _ ax,endpath⟩
end A5

/-! ## Shapes -/
namespace A5
variable {V : Type} [DecidableEq V]
set_option linter.unusedSectionVars false
set_option grind.warning false
set_option maxHeartbeats 1200000

def Single (F : Graph V) := ∃ a b, ∀ i j, F i j → Pair a b i j

/-- The two-clique template. A blue crossing may also be red. -/
structure TShape (R B : Graph V) (k : Nat) where
  p : Split V (2*k-1) (2*k-1)
  c : V
  d : V
  pure : ∀ i j, (i ∈ p.u ↔ j ∈ p.u) → ¬R i j
  cross : ∀ i j, i ∈ p.u → j ∈ p.x → B i j → i = c ∧ j = d

theorem tSingle {F R B : Graph V} {k : Nat} (o : Old F R B) (t : TShape R B k) :
    Single F := by
  refine ⟨t.c,t.d,?_⟩
  intro i j e
  obtain ⟨r,b⟩ := (o.2.2.2 i j).mp e
  have diff := fun h => t.pure i j h r
  by_cases hi : i ∈ t.p.u
  · exact .inl (t.cross i j hi ((t.p.mem j).mpr (by grind)) b)
  exact .inr (t.cross j i (by grind) ((t.p.mem i).mpr hi) (o.2.1.2 _ _ b)).symm

theorem tRed {F R B : Graph V} {k n : Nat} (o : Old F R B) (t : TShape R B k)
    (odd : n%2 = 1) (hk : 3 ≤ k) (hn : 2*k ≤ n) (hi : n ≤ 3*k)
    {a b : V} (ha : a ∈ t.p.u) (hb : b ∈ t.p.x) : Forbidden R n a b := by
  have ux := fun i => (t.p.mem i).mp
  have red : ∀ i j, i ∈ t.p.u → j ∈ t.p.x → (i ≠ t.c ∨ j ≠ t.d) → R i j := by
    intro i j iu jx h
    have ne : i ≠ j := by rintro rfl; exact ux _ jx iu
    exact (o.2.2.1 _ _ ne).resolve_right (fun e => by have := t.cross i j iu jx e; grind)
  have gap : Gaps R t.p.u t.p.x 1 := by
    intro i j ix jx _
    refine ⟨[t.c],by simp,?_⟩
    intro z zu nz
    simp at nz
    exact ⟨o.1.2 _ _ (red _ _ zu ix (.inl nz)),red _ _ zu jx (.inl nz)⟩
  have lx := t.p.lx
  have lu := t.p.lu
  obtain ⟨x,hx,avoid⟩ := fresh (bans := [b,t.d]) t.p.nx (by simp; omega)
  simp at avoid
  obtain ⟨l,nl,ll,sl⟩ := interiors t.p.nx hx hb avoid.1
  let xs := l.take (n/2-2)
  have len : xs.length = n/2-2 := by simp [xs,Nat.min_eq_left (by omega : n/2-2 ≤ l.length)]
  have sub : (x::b::xs) ⊆ t.p.x := by
    intro i im
    apply sl
    simp only [List.mem_cons] at *
    exact im.imp_right fun h => h.imp_right fun m => List.mem_of_mem_take m
  have nx : (x::b::xs).Nodup := nl.sublist
    ((List.take_sublist _ _).cons₂ b |>.cons₂ x)
  obtain ⟨w,hw,nw,lw,sw⟩ := weave gap t.p.nu ux nx sub [a] (by simp; omega)
  have ax := ux x hx
  have ab := ux b hb
  have skip : ∀ i, i ∈ w → i ≠ a ∧ i ≠ b ∧ i ≠ x := by
    intro i im
    rcases sw i im with h|⟨h,h'⟩
    · have := ux i (sub (by simp [h]))
      simp at nx; grind
    simp at h'; grind
  have nd : (a::b::x::w).Nodup := by simp [nw]; grind
  exact closeStar nd (by simp; omega) (by simp) (by simp) ⟨red _ _ ha hx (.inr avoid.2),hw⟩

theorem tPairs {F R B : Graph V} {k n : Nat} (o : Old F R B) (t : TShape R B k)
    (odd : n%2 = 1) (hk : 3 ≤ k) (hn : 2*k ≤ n) (hi : n ≤ 3*k) :
    BalancedPairs R B n k := by
  refine ⟨t.p,fun _ _ => tRed o t odd hk hn hi,?_⟩
  have clique : ∀ u : List V, u.Nodup → u.length = 2*k-1 →
      (∀ i j, i ∈ u → j ∈ u → (i ∈ t.p.u ↔ j ∈ t.p.u)) →
      ∀ i j, i ∈ u → j ∈ u → i ≠ j → Forbidden B (2*k) i j := by
    intro u nd len same i j im jm ne
    apply denseForbidden nd (by omega) _ im jm ne
    refine ⟨[],by simp; omega,?_⟩
    intro x y xm ym xy no
    exact False.elim (t.pure x y (same x y xm ym) ((o.2.2.1 _ _ xy).resolve_right no))
  intro i j iff' ne
  by_cases m : i ∈ t.p.u
  · exact clique t.p.u t.p.nu t.p.lu (by intros; grind) i j m (iff'.mp m) ne
  have d := fun x => (t.p.mem x).mp
  exact clique t.p.x t.p.nx t.p.lx (by intros; grind) i j
    ((t.p.mem _).mpr m) ((t.p.mem _).mpr (by grind)) ne

/-- The numerical restrictions needed on the large part of a type S template. -/
structure SShape (R : Graph V) (n k : Nat) where
  p : Split V (n-1) (k-1)
  one : ∀ x, x ∈ p.x → ∀ i j, i ∈ p.u → j ∈ p.u → R x i → R x j → i = j
  dense : Dense R p.u

theorem crossOfOne {F R B : Graph V} {k n : Nat} (o : Old F R B) (s : SShape R n k) :
    Cross B s.p.u s.p.x := by
  intro x mx i j mi mj ne
  have red : ∀ z, z ∈ s.p.u → ¬ B x z → R x z := by
    intro z mz h
    exact (o.2.2.1 x z (by rintro rfl; exact (s.p.mem _).mp mx mz)).resolve_right h
  by_cases e : B x i
  · exact .inl e
  exact .inr (Classical.byContradiction fun no => ne
    (s.one x mx i j mi mj (red i mi e) (red j mj no)))

theorem sPairs {F R B : Graph V} {k n : Nat} (o : Old F R B) (s : SShape R n k)
    (hk : 3 ≤ k) (hn : 2*k ≤ n) : PairBounds R B n k := by
  have cr := crossOfOne o s
  obtain ⟨x,mx,_⟩ := fresh (bans := []) s.p.nx (by rw [s.p.lx]; simp; omega)
  obtain ⟨z,uniq⟩ := pick (P := fun i => i ∈ s.p.u ∧ ¬ Access B s.p.x i) x (by
    intro i j hi hj ne
    rcases cr x mx i j hi.1 hj.1 ne with h|h
    · exact hi.2 ⟨x,mx,h⟩
    exact hj.2 ⟨x,mx,h⟩)
  refine ⟨s.p,z,fun _ _ => denseForbidden s.p.nu (by rw [s.p.lu]; omega) s.dense,?_⟩
  intro i j hi hj iz jz ne
  have acc : ∀ a, a ∈ s.p.u → a ≠ z → Access B s.p.x a :=
    fun a ma az => Classical.byContradiction fun h => az (uniq a ⟨ma,h⟩)
  have h := crossForbidden s.p o.2.1 cr (by omega) (by omega) hi hj ne
    (acc i hi iz) (acc j hj jz)
  rwa [show 2*(k-1)+2 = 2*k by omega] at h

theorem singleSplit {F : Graph V} (H : Host V) (sf : Simple F) {k : Nat}
    (hk : 3 ≤ k) (order : H.all.length = 4*k-2) (h : Single F) :
    ∃ (p : Split V (2*k-1) (2*k-1)) (a b : V),
      a ∈ p.u ∧ b ∈ p.x ∧ ∀ i j, F i j → Pair a b i j := by
  obtain ⟨a,b,ab,wild⟩ : ∃ a b, a ≠ b ∧ ∀ i j, F i j → Pair a b i j := by
    obtain ⟨a,b,w⟩ := h
    by_cases e : a = b
    · subst b
      obtain ⟨u,v,_,_,ne⟩ := twoRoots H.nd (by omega)
      refine ⟨u,v,ne,?_⟩
      intro i j f
      have eq := w i j f
      have : i = j := by unfold Pair at eq; grind
      subst j; exact False.elim (sf.1 i f)
    exact ⟨a,b,e,w⟩
  obtain ⟨l,nl,ll,sl⟩ := interiors H.nd (H.full a) (H.full b) ab
  let u := a :: l.take (2*k-2)
  have nu : u.Nodup := by
    simp at nl
    exact List.nodup_cons.mpr ⟨fun m => nl.1.2 (List.mem_of_mem_take m),
      nl.2.2.sublist (List.take_sublist ..)⟩
  have lu : u.length = 2*k-1 := by simp [u]; omega
  let x := H.all.filter fun i => decide (i ∉ u)
  have mem : ∀ i, i ∈ x ↔ i ∉ u := by intro i; simp [x,H.full]
  have nx : x.Nodup := H.nd.sublist List.filter_sublist
  have lx : x.length = 2*k-1 := by
    have length := cutLength H.all (fun i => decide (i ∉ u))
    have eq : ∀ i, i ∈ H.all.filter (fun i => !(decide (i ∉ u))) ↔ i ∈ u := by
      intro i; simp [H.full]
    have left := size_le nu (w := H.all.filter (fun i => !(decide (i ∉ u))))
      (fun i hi => (eq i).mpr hi)
    have right := size_le (H.nd.sublist (List.filter_sublist (p := fun i => !(decide (i ∉ u)))))
      (w := u) (fun i hi => (eq i).mp hi)
    unfold x
    omega
  refine ⟨⟨u,x,lu,lx,nu,nx,mem⟩,a,b,List.mem_cons_self ..,(mem b).mpr ?_,wild⟩
  simp at nl
  exact fun m => (List.mem_cons.mp m).elim (Ne.symm ab) (fun t => nl.2.1 (List.mem_of_mem_take t))

def OnlyT (F : Graph V) (n k : Nat) :=
  PairInput F n k (fun R B => Nonempty (TShape R B k))

theorem balancedClassification {F : Graph V} (H : Host V) (sf : Simple F) {n k : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (hi : n ≤ 3*k) (odd : n%2 = 1)
    (order : H.all.length = 4*k-2) (part : OnlyT F n k) :
    ((∃ d, Attains F n (2*k) d) ↔ Single F) ∧
      (Single F → Maximum F n (2*k) (2*k)) := by
  have sharp : Single F → Maximum F n (2*k) (2*k) := by
    intro h
    obtain ⟨p,a,b,ha,hb,w⟩ := singleSplit H sf hk order h
    apply balancedMaximum sf odd hk p a b ha hb w
    intro R B o r l
    obtain ⟨t⟩ := part R B o r l
    exact .inl (tPairs o t odd hk hn hi)
  refine ⟨⟨?_,fun h => ⟨_,(sharp h).1⟩⟩,sharp⟩
  rintro ⟨_,R,B,r,b,sr,sb,co,ex,_,_,hr,hb⟩
  have o : Old F R B := ⟨sr,sb,co,ex⟩
  obtain ⟨t⟩ := part R B o (emptyStar hr) (emptyStar hb)
  exact tSingle o t

end A5

/-! ## Sharp -/
namespace A5
variable {V : Type} [DecidableEq V]
set_option linter.unusedSectionVars false
set_option grind.warning false
set_option maxHeartbeats 1800000

/-- Fill all remaining gaps and close at the prescribed last outside vertex. -/
theorem finishGaps {G : Graph V} {q m : Nat} (p : Split V q m)
    (sg : Simple G) (cr : Cross G p.u p.x) (ban : List V)
    {x y : V} {xs : List V} (hx : x ∈ p.x)
    (nd : (y::xs).Nodup) (sub : (y::xs) ⊆ p.x)
    (first : x = (xs.headD y)) (room : xs.length + ban.length + 2 ≤ q) :
    (∃ w, Chain G x w y ∧ (x::w).Nodup ∧ (x::w).length = 2*xs.length ∧
      ∀ i, i ∈ x::w → i ∈ xs ∨ (i ∈ p.u ∧ i ∉ ban))
    ∨ xs = [] := by
  cases xs with
  | nil => exact .inr rfl
  | cons t ts =>
    simp at first
    subst t
    have n : (x::y::ts).Nodup := by simp at nd ⊢; grind
    have s : x::y::ts ⊆ p.x := by
      intro i hi; apply sub; simp at hi ⊢; grind
    obtain ⟨w,hw,nw,lw,sw⟩ := weave (gapTwo sg cr) p.nu (fun i => (p.mem i).mp)
      n s ban (by rw [p.lu]; simp at room; omega)
    left
    refine ⟨w,hw,List.nodup_cons.mpr ⟨?_,nw⟩,by simp; omega,?_⟩
    · intro h
      rcases sw x h with m|m
      · simp at n; grind
      exact (p.mem _).mp hx m.1
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · exact .inl (by simp)
    exact (sw i h).imp_left fun m => List.mem_cons_of_mem _ m

theorem fromInside {G : Graph V} {q m : Nat} (p : Split V q m)
    (sg : Simple G) (cr : Cross G p.u p.x) (ban : List V)
    {d y : V} {xs : List V} (nd : (y::xs).Nodup) (sub : (y::xs) ⊆ p.x)
    (first : G d (xs.headD y)) (room : xs.length + ban.length + 2 ≤ q ∨ xs = []) :
    ∃ w, Chain G d w y ∧ w.Nodup ∧ w.length = 2*xs.length ∧
      ∀ i, i ∈ w → i ∈ xs ∨ (i ∈ p.u ∧ i ∉ ban) := by
  cases xs with
  | nil => exact ⟨[],first,by simp,rfl,by simp⟩
  | cons x xs =>
    have hx : x ∈ p.x := sub (by simp)
    obtain ⟨w,hw,nw,lw,sw⟩ := (finishGaps p sg cr ban hx nd sub rfl
      (room.resolve_right (by simp))).resolve_right (by simp)
    exact ⟨x::w,⟨first,hw⟩,nw,lw,sw⟩

theorem blueIncident {G : Graph V} {q m : Nat} (p : Split V q m)
    (sg : Simple G) (cr : Cross G p.u p.x) (room : m+3 ≤ q)
    {a d x y : V} {b : List V} (ma : a ∈ p.u) (md : d ∈ p.u)
    (mx : x ∈ p.x) (my : y ∈ p.x) (ne : x ≠ y)
    (ba : a ∈ b) (by' : y ∈ b) (ad : G a d) (dx : G d x) :
    Nonempty (Cycle (adjoin G b) (2*m+2)) := by
  obtain ⟨xs,nx,lx,sx⟩ := interiors p.nx mx my ne
  have lm := p.lx
  have nd : (y::x::xs).Nodup := by simp at nx ⊢; grind
  have sub : y::x::xs ⊆ p.x := by intro i hi; apply sx; simp at hi ⊢; grind
  obtain ⟨w,hw,nw,lw,sw⟩ := fromInside p sg cr [a,d] nd sub dx (.inl (by simp; omega))
  have ay := (p.mem _).mp my
  have skip : ∀ i, i ∈ w → i ≠ a ∧ i ≠ d ∧ i ≠ y := by
    intro i im
    rcases sw i im with h|⟨h,t⟩
    · have := (p.mem i).mp (sub (List.mem_cons_of_mem _ h))
      have := (List.nodup_cons.mp nd).1
      grind
    simp at t; grind
  have an : a ≠ d := by rintro rfl; exact sg.1 _ ad
  have nn : (a::y::d::w).Nodup := by simp [nw]; grind
  exact closeStar nn (by simp at lw ⊢; omega) ba by' ⟨ad,hw⟩

theorem blueSeparate {G : Graph V} {q m : Nat} (p : Split V q m)
    (sg : Simple G) (cr : Cross G p.u p.x) (room : m+3 ≤ q)
    {a c d x y : V} {b : List V} (ma : a ∈ p.u) (mc : c ∈ p.u) (md : d ∈ p.u)
    (mx : x ∈ p.x) (my : y ∈ p.x) (ne : x ≠ y) (ac : a ≠ c) (ad : a ≠ d)
    (ba : a ∈ b) (by' : y ∈ b) (ax : G a x) (xc : G x c) (xd : G x d) (cd : G c d) :
    Nonempty (Cycle (adjoin G b) (2*m+2)) := by
  obtain ⟨xs,nx,lx,sx⟩ := interiors p.nx mx my ne
  have lm := p.lx
  have nd := (List.nodup_cons.mp nx).2
  have sub : y::xs ⊆ p.x := fun _ hi => sx (List.mem_cons_of_mem _ hi)
  have t : xs.headD y ∈ p.x := by cases xs <;> apply sub <;> simp
  have cn : c ≠ d := by rintro rfl; exact sg.1 _ cd
  obtain ⟨i,j,perm,ij,je⟩ : ∃ i j, Pair c d i j ∧ G i j ∧ G j (xs.headD y) := by
    rcases cr _ t _ _ mc md cn with e|e
    · exact ⟨d,c,.inr ⟨rfl,rfl⟩,sg.2 _ _ cd,sg.2 _ _ e⟩
    exact ⟨c,d,.inl ⟨rfl,rfl⟩,cd,sg.2 _ _ e⟩
  obtain ⟨w,hw,nw,lw,sw⟩ := fromInside p sg cr [a,c,d] nd sub je (.inl (by simp; omega))
  have ay := (p.mem _).mp my
  have xa := (p.mem _).mp mx
  have skip : ∀ v, v ∈ w → v ≠ a ∧ v ≠ c ∧ v ≠ d ∧ v ≠ x ∧ v ≠ y := by
    intro v im
    rcases sw v im with h|⟨h,t'⟩
    · have := (p.mem v).mp (sub (List.mem_cons_of_mem _ h))
      simp at nx; grind
    simp at t'; grind
  unfold Pair at perm
  have nn : (a::y::x::i::j::w).Nodup := by rcases perm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [nw] <;> grind
  exact closeStar nn (by simp; omega) ba by' ⟨ax,by grind,ij,hw⟩

/-- Drop a nonterminal endpoint of a fault, if possible. -/
theorem shorter {G : Graph V} {a b : V} {l : List V} (es : List (V × V))
    (nd : (a::b::l).Nodup) (big : 2*es.length+1 ≤ l.length) (size : 3 ≤ l.length)
    (miss : ∀ i j, i ∈ a::b::l → j ∈ a::b::l → i ≠ j → ¬Pair a b i j →
      ¬G i j → Fault es i j) :
    ∃ w, Chain G a w b ∧ (a::b::w).Nodup ∧ w.length+1 = l.length ∧ w ⊆ l := by
  induction es with
  | nil =>
    obtain ⟨z,hz,_⟩ := fresh (bans := []) (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
      (by simp; omega)
    have le := List.length_erase_of_mem hz
    obtain ⟨w,hw,nw,lw,sw⟩ := densePath (G := G) (l := l.erase z) []
      (nd.sublist ((List.erase_sublist ..).cons₂ b |>.cons₂ a))
      (by simp; omega) (by
        have sub : (a::b::l.erase z) ⊆ a::b::l :=
          ((List.erase_sublist ..).cons₂ b |>.cons₂ a).subset
        exact fun _ _ hi hj => miss _ _ (sub hi) (sub hj))
    exact ⟨w,hw,nw,by omega,fun _ m => List.mem_of_mem_erase (sw m)⟩
  | cons e es ih =>
    obtain ⟨c,d⟩ := e
    simp only [List.length_cons] at big
    by_cases use : ∃ z, z ∈ l ∧ (z = c ∨ z = d)
    · obtain ⟨z,hz,ze⟩ := use
      have le := List.length_erase_of_mem hz
      have nl := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
      have sub : ∀ i, i ∈ a::b::l.erase z → i ∈ a::b::l ∧ i ≠ z := by
        intro i hi
        simp only [List.nodup_cons,List.mem_cons,nl.mem_erase_iff] at *
        grind
      obtain ⟨w,hw,nw,lw,sw⟩ := densePath (G := G) (l := l.erase z) es
        (nd.sublist ((List.erase_sublist ..).cons₂ b |>.cons₂ a)) (by omega) (by
          intro i j hi hj ne ab no
          have si := sub i hi
          have sj := sub j hj
          exact (faultHead (miss i j si.1 sj.1 ne ab no)).resolve_left (by unfold Pair; grind))
      exact ⟨w,hw,nw,by omega,fun _ m => List.mem_of_mem_erase (sw m)⟩
    apply ih (by omega)
    intro i j hi hj ne ab no
    apply (faultHead (miss i j hi hj ne ab no)).resolve_left
    intro pair
    have nc : c ∉ l := fun h => use ⟨c,h,.inl rfl⟩
    have nd' : d ∉ l := fun h => use ⟨d,h,.inr rfl⟩
    simp only [List.mem_cons] at hi hj
    unfold Pair at *
    grind

theorem redDetour {G : Graph V} {u r : List V} {n : Nat} (nd : u.Nodup)
    (len : u.length+1 = n) (big : 6 ≤ n) (dense : Dense G u)
    {a b x : V} (ha : a ∈ u) (hb : b ∈ u) (ne : a ≠ b) (hx : x ∉ u)
    (rx : x ∈ r) (rb : b ∈ r) (xa : G x a) :
    Nonempty (Cycle (adjoin G r) n) := by
  obtain ⟨es,le,miss⟩ := dense
  obtain ⟨l,nl,ll,sl⟩ := interiors nd ha hb ne
  obtain ⟨w,hw,nw,lw,sw⟩ := shorter (G := G) es nl (by omega) (by omega)
    (fun _ _ hi hj _ne _ => miss _ _ (sl hi) (sl hj) _ne)
  have xw : x ∉ w := fun h => hx (sl (by simp [sw h]))
  have nn : (x::b::a::w).Nodup := by simp at nw ⊢; grind
  exact closeStar nn (by simp; omega) rx rb ⟨xa,hw⟩

theorem blockedEdge {G : Graph V} {q m : Nat} (p : Split V q m)
    (sg : Simple G) (cr : Cross G p.u p.x) (room : m+3 ≤ q) (big : 2 ≤ m)
    {z a : V} {b : List V} (mz : z ∈ p.u) (ma : a ∈ p.u) (az : a ≠ z)
    (bz : z ∈ b) (ba : a ∈ b) (full : p.x ⊆ b) (no : ¬ Access G p.x z)
    (safe : ¬ Nonempty (Cycle (adjoin G b) (2*m+2))) :
    ∀ i j, i ∈ p.u → j ∈ p.u → ¬G i j := by
  obtain ⟨x,y,hx,hy,ne⟩ := twoRoots p.nx (by rw [p.lx]; omega)
  have all : ∀ t, t ∈ p.u → t ≠ z → G x t := fun t mt tz =>
    (cr x hx t z mt mz tz).resolve_right (fun e => no ⟨x,hx,e⟩)
  have inc : ∀ i j, i ∈ p.u → j ∈ p.u → i ∈ b → j ≠ z → ¬G i j := by
    intro i j mi mj bi jz e
    exact safe (blueIncident p sg cr room mi mj hx hy ne bi (full hy) e (sg.2 _ _ (all j mj jz)))
  intro i j mi mj e
  have ij : i ≠ j := by rintro rfl; exact sg.1 _ e
  have iz : i ≠ z := by rintro rfl; exact inc i j mi mj bz (Ne.symm ij) e
  have jz : j ≠ z := by rintro rfl; exact inc j i mj mi bz ij (sg.2 _ _ e)
  have ai : a ≠ i := by rintro rfl; exact inc a j mi mj ba jz e
  have aj : a ≠ j := by rintro rfl; exact inc a i mj mi ba iz (sg.2 _ _ e)
  exact safe (blueSeparate p sg cr room ma mi mj hx hy ne ai aj ba (full hy)
    (sg.2 _ _ (all a ma az)) (all i mi iz) (all j mj jz) e)
end A5

/-! ## Upper -/
namespace A5
variable {V : Type} [DecidableEq V]
set_option linter.unusedSectionVars false
set_option grind.warning false
set_option maxHeartbeats 1200000

def Extension (R B : Graph V) (n k : Nat) (r b : List V) :=
  (r ++ b).Nodup ∧ ¬ Nonempty (Cycle (adjoin R r) n) ∧
    ¬ Nonempty (Cycle (adjoin B b) (2*k))

theorem seats {F R B : Graph V} {k n : Nat} (o : Old F R B) (s : SShape R n k)
    (hk : 3 ≤ k) (hn : 2*k ≤ n) {r b : List V} (ext : Extension R B n k r b)
    (extra : List V) (acc : ∀ i, i ∈ s.p.u → i ∉ extra → Access B s.p.x i) :
    (r ++ b).length ≤ k+1+extra.length ∧
    (k+1+extra.length ≤ (r ++ b).length →
      s.p.x ⊆ r ++ b ∧ extra ⊆ r ++ b ∧
      (∃ a, a ∈ s.p.u ∧ a ∈ r ∧ a ∉ extra) ∧
      (∃ a, a ∈ s.p.u ∧ a ∈ b ∧ a ∉ extra)) := by
  obtain ⟨z,_,_⟩ := fresh (bans := []) s.p.nu (by rw [s.p.lu]; simp; omega)
  obtain ⟨d,red⟩ := pick (P := fun i => i ∈ s.p.u ∧ i ∈ r) z (by
    intro i j hi hj ne
    exact avoid ext.2.1 hi.2 hj.2 (denseForbidden s.p.nu (by rw [s.p.lu]; omega)
      s.dense hi.1 hj.1 ne))
  obtain ⟨e,blue⟩ := pick (P := fun i => i ∈ s.p.u ∧ i ∈ b ∧ i ∉ extra) z (by
    intro i j hi hj ne
    have h := crossForbidden s.p o.2.1 (crossOfOne o s) (by omega) (by omega) hi.1 hj.1 ne
      (acc i hi.1 hi.2.2) (acc j hj.1 hj.2.2)
    rw [show 2*(k-1)+2 = 2*k by omega] at h
    exact avoid ext.2.2 hi.2.1 hj.2.1 h)
  let w := extra ++ s.p.x
  have lw : w.length = extra.length + (k-1) := by simp [w,s.p.lx]
  have side : ∀ i, i ∉ w → i ∈ s.p.u ∧ i ∉ extra := by
    intro i h
    simp [w,s.p.mem] at h
    exact h.symm
  have cover : r ++ b ⊆ d::e::w := by
    intro i hi
    by_cases m : i ∈ w
    · simp [m]
    obtain ⟨iu,ie⟩ := side i m
    rcases List.mem_append.mp hi with t|t
    · exact List.mem_cons.mpr (.inl (red i ⟨iu,t⟩))
    simp [blue i ⟨iu,t,ie⟩]
  have le := size_le ext.1 cover
  simp only [List.length_cons] at le
  refine ⟨by omega,?_⟩
  intro large
  have inc : w ⊆ r ++ b := by
    intro i hi
    apply Classical.byContradiction
    intro no
    have u := size_le (List.nodup_cons.mpr ⟨no,ext.1⟩) (w := d::e::w) (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|m
      · simp [hi]
      exact cover m)
    simp only [List.length_cons] at u
    omega
  refine ⟨fun _ h => inc (List.mem_append_right _ h),fun _ h => inc (List.mem_append_left _ h),?_,?_⟩
  · obtain ⟨i,mi,ni⟩ := fresh (bans := e::w) ext.1 (by rw [List.length_cons]; omega)
    obtain ⟨ne,nw⟩ := not_or.mp (fun h => ni (List.mem_cons.mpr h))
    obtain ⟨iu,ie⟩ := side _ nw
    exact ⟨i,iu,(List.mem_append.mp mi).resolve_right (fun t => ne (blue i ⟨iu,t,ie⟩)),ie⟩
  obtain ⟨i,mi,ni⟩ := fresh (bans := d::w) ext.1 (by rw [List.length_cons]; omega)
  obtain ⟨ne,nw⟩ := not_or.mp (fun h => ni (List.mem_cons.mpr h))
  obtain ⟨iu,ie⟩ := side _ nw
  exact ⟨i,iu,(List.mem_append.mp mi).resolve_left (fun t => ne (red i ⟨iu,t⟩)),ie⟩

theorem blockedCross {F R B : Graph V} {k n : Nat} (o : Old F R B) (s : SShape R n k)
    {z : V} (mz : z ∈ s.p.u) (no : ¬Access B s.p.x z) :
    ∀ x, x ∈ s.p.x → R x z ∧ ∀ i, i ∈ s.p.u → ¬F x i := by
  intro x hx
  have r := (o.2.2.1 x z (by rintro rfl; exact (s.p.mem _).mp hx mz)).resolve_right
    (fun t => no ⟨x,hx,t⟩)
  refine ⟨r,?_⟩
  intro i hi f
  obtain ⟨ri,bi⟩ := (o.2.2.2 _ _).mp f
  have eq := s.one x hx i z hi mz ri r
  exact no ⟨x,hx,eq ▸ bi⟩

theorem upperSupport {F R B : Graph V} {k n : Nat} (o : Old F R B) (s : SShape R n k)
    (hk : 3 ≤ k) (hn : 2*k ≤ n) {r b : List V} (ext : Extension R B n k r b) :
    (r ++ b).length ≤ k+2 ∧
      (k+2 ≤ (r ++ b).length → SmallSupport F (n-1)) := by
  by_cases h : ∃ z, z ∈ s.p.u ∧ ¬ Access B s.p.x z
  · obtain ⟨z,mz,no⟩ := h
    have cr := crossOfOne o s
    obtain ⟨x,mx,_⟩ := fresh (bans := []) s.p.nx (by rw [s.p.lx]; simp; omega)
    have acc : ∀ i, i ∈ s.p.u → i ∉ [z] → Access B s.p.x i := by
      intro i mi ni
      simp at ni
      exact ⟨x,mx,(cr x mx i z mi mz ni).resolve_right (fun e => no ⟨x,mx,e⟩)⟩
    obtain ⟨le,sat⟩ := seats o s hk hn ext [z] acc
    refine ⟨le,?_⟩
    intro big
    obtain ⟨sub,zs,⟨d,md,rd,dz⟩,⟨a,ma,ba,az⟩⟩ := sat big
    simp at dz az
    have bz := (List.mem_append.mp (zs (show z ∈ [z] by simp))).resolve_left (fun rz =>
      avoid ext.2.1 rd rz (denseForbidden s.p.nu (by rw [s.p.lu]; omega) s.dense md mz dz))
    have bc := blockedCross o s mz no
    have full : s.p.x ⊆ b := by
      intro t mt
      exact (List.mem_append.mp (sub mt)).resolve_left (fun rt => ext.2.1
        (redDetour s.p.nu (by rw [s.p.lu]; omega) (by omega) s.dense mz md (Ne.symm dz)
          ((s.p.mem t).mp mt) rt rd (bc t mt).1))
    have saf := ext.2.2
    rw [←show 2*(k-1)+2 = 2*k by omega] at saf
    have none := blockedEdge s.p o.2.1 cr (by omega) (by omega) mz ma az bz ba full no saf
    refine ⟨s.p.u,s.p.nu,by have := s.p.lu; omega,?_⟩
    intro i mi j f
    obtain ⟨r',b'⟩ := (o.2.2.2 _ _).mp f
    by_cases mj : j ∈ s.p.u
    · exact none i j mi mj b'
    exact (bc j ((s.p.mem j).mpr mj)).2 i mi
      ((o.2.2.2 _ _).mpr ⟨o.1.2 _ _ r',o.2.1.2 _ _ b'⟩)
  have le := (seats o s hk hn ext [] (fun i hi _ =>
    Classical.byContradiction fun no => h ⟨i,hi,no⟩)).1
  simp only [List.length_nil] at le
  exact ⟨by omega,fun hh => False.elim (by omega)⟩
end A5

/-! ## Middle -/
namespace A5
variable {V : Type} [DecidableEq V]
set_option linter.unusedSectionVars false
set_option grind.warning false
set_option maxHeartbeats 1300000

/-- A partition certificate for the second degree tier. The Boolean selects
    the construction with no wild crossings and two possible internal edges. -/
def Witness (F : Graph V) (n k : Nat) :=
  ∃ (p : Split V (n-1) (k-1)) (z d e t : V) (block : Bool), z ∈ p.u ∧
    (∀ i j, i ∈ p.x → j ∈ p.u → F i j → j = z ∧ block = false) ∧
    (∀ i j, i ∈ p.u → j ∈ p.u → F i j →
      Pair d e i j ∨ (block = true ∧ Pair z t i j)) ∧
    (block = true → z ≠ d ∧ z ≠ e)

def Middle (F : Graph V) (n k : Nat) := Wide F (n-1) ∨ Witness F n k

theorem middleStar {F : Graph V} (H : Host V) (sf : Simple F) {n k : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = n-1 + (k-1))
    (h : Middle F n k) : Attains F n (2*k) (k+1) := by
  rcases h with low|⟨p,z,d,e,t,block,mz,cross,spare,no⟩
  · exact lowStar H sf hk hn order low
  obtain ⟨a,ma,ne⟩ := fresh (bans := [z]) p.nu (by rw [p.lu]; simp; omega)
  simp at ne
  exact specialStar sf hk hn p z a d e t mz ma (Ne.symm ne) block cross spare no

/-- With an internal wild edge, two distinct active roots contradict saturation. -/
theorem uniqueRoot {F R B : Graph V} {k n : Nat} (o : Old F R B) (s : SShape R n k)
    (hk : 3 ≤ k) (hn : 2*k ≤ n) {r b : List V} (ext : Extension R B n k r b)
    (large : k+1 ≤ (r ++ b).length) (all : ∀ i, i ∈ s.p.u → Access B s.p.x i)
    {c d : V} (mc : c ∈ s.p.u) (md : d ∈ s.p.u) (cd : F c d) :
    ∃ z, z ∈ s.p.u ∧ ∀ x i, x ∈ s.p.x → i ∈ s.p.u → F x i → i = z := by
  obtain ⟨sub,_,⟨v,mv,rv,_⟩,⟨a,ma,ba,_⟩⟩ :=
    (seats o s hk hn ext [] (fun i hi _ => all i hi)).2 large
  have cr := crossOfOne o s
  have full : ∀ x i, x ∈ s.p.x → i ∈ s.p.u → F x i →
      ∀ j, j ∈ s.p.u → B x j := by
    intro x i mx mi f j mj
    obtain ⟨r',b'⟩ := (o.2.2.2 _ _).mp f
    by_cases ij : i = j
    · exact ij ▸ b'
    have ne : x ≠ j := by rintro rfl; exact (s.p.mem _).mp mx mj
    exact (o.2.2.1 x j ne).resolve_left fun e => ij (s.one x mx i j mi mj r' e)
  by_cases h : ∃ x i, x ∈ s.p.x ∧ i ∈ s.p.u ∧ F x i ∧ i ≠ v
  · obtain ⟨y,i,my,mi,fy,iv⟩ := h
    have by' := (List.mem_append.mp (sub my)).resolve_left fun ry => ext.2.1
      (redDetour s.p.nu (by rw [s.p.lu]; omega) (by omega) s.dense mi mv iv
        ((s.p.mem _).mp my) ry rv ((o.2.2.2 _ _).mp fy).1)
    refine ⟨i,mi,?_⟩
    intro x j mx mj fx
    apply Classical.byContradiction
    intro ne
    have xy : x ≠ y := by
      rintro rfl
      exact ne (s.one x mx j i mj mi ((o.2.2.2 _ _).mp fx).1 ((o.2.2.2 _ _).mp fy).1)
    have xx := full x j mx mj fx
    have e := ((o.2.2.2 _ _).mp cd).2
    have saf := ext.2.2
    rw [←show 2*(k-1)+2 = 2*k by omega] at saf
    apply saf
    by_cases ac : a = c
    · subst c
      exact blueIncident s.p o.2.1 cr (by omega) ma md mx my xy ba by' e
        (o.2.1.2 _ _ (xx d md))
    by_cases ad : a = d
    · subst d
      exact blueIncident s.p o.2.1 cr (by omega) ma mc mx my xy ba by'
        (o.2.1.2 _ _ e) (o.2.1.2 _ _ (xx c mc))
    exact blueSeparate s.p o.2.1 cr (by omega) ma mc md mx my xy ac ad ba by'
      (o.2.1.2 _ _ (xx a ma)) (xx c mc) (xx d md) e
  exact ⟨v,mv,fun x i mx mi f => Classical.byContradiction
    fun ne => h ⟨x,i,mx,mi,f,ne⟩⟩

/-- Type I data in the accessible case. The label is constant along
    the wild graph after ignoring its internal U edges. -/
def OpenCase (F : Graph V) {q m : Nat} (p : Split V q m) :=
  (∃ c d, ∀ i j, i ∈ p.u → j ∈ p.u → F i j → Pair c d i j) ∧
  ∃ f : V → V, Sep f p.u ∧ ∀ i j, F i j → ¬(i ∈ p.u ∧ j ∈ p.u) → f i = f j

/-- Missing access singles out z. Either slot may be unused.
    The pair avoiding z has two distinct endpoints in U. -/
def ClosedCase (F : Graph V) {q m : Nat} (p : Split V q m) (z : V) :=
  ∃ d e t, d ∈ p.u ∧ e ∈ p.u ∧ d ≠ e ∧ z ≠ d ∧ z ≠ e ∧
    ∀ i j, i ∈ p.u → j ∈ p.u → F i j → Pair d e i j ∨ Pair z t i j

structure Regular (F R B : Graph V) (n k : Nat) extends SShape R n k where
  openPart : (∀ i, i ∈ p.u → Access B p.x i) → OpenCase F p
  closedPart : ∀ z, z ∈ p.u → ¬Access B p.x z → ClosedCase F p z

theorem middleNecessary {F R B : Graph V} {k n : Nat} (o : Old F R B)
    (s : Regular F R B n k) (hk : 3 ≤ k) (hn : 2*k ≤ n) {r b : List V}
    (ext : Extension R B n k r b) (large : k+1 ≤ (r ++ b).length) :
    Middle F n k := by
  by_cases h : ∃ z, z ∈ s.p.u ∧ ¬ Access B s.p.x z
  · obtain ⟨z,mz,no⟩ := h
    obtain ⟨d,e,t,_,_,_,zd,ze,edge⟩ := s.closedPart z mz no
    exact .inr ⟨s.p,z,d,e,t,true,mz,
      fun i j mi mj f => False.elim ((blockedCross o s.toSShape mz no i mi).2 j mj f),
      fun i j mi mj f => (edge i j mi mj f).imp_right fun p => ⟨rfl,p⟩,fun _ => ⟨zd,ze⟩⟩
  have all : ∀ i, i ∈ s.p.u → Access B s.p.x i := fun i mi =>
    Classical.byContradiction fun no => h ⟨i,mi,no⟩
  obtain ⟨⟨d,e,edge⟩,f,sep,inv⟩ := s.openPart all
  by_cases ex : ∃ i j, i ∈ s.p.u ∧ j ∈ s.p.u ∧ F i j
  · obtain ⟨i,j,mi,mj,w⟩ := ex
    obtain ⟨z,mz,root⟩ := uniqueRoot o s.toSShape hk hn ext large all mi mj w
    exact .inr ⟨s.p,z,d,e,z,false,mz,fun x y mx my t => ⟨root _ _ mx my t,rfl⟩,
      fun x y mx my t => .inl (edge _ _ mx my t),by simp⟩
  exact .inl ⟨f,s.p.u,fun i j t => inv i j t (fun m => ex ⟨i,j,m.1,m.2,t⟩),
    s.p.nu,sep,by have := s.p.lu; omega⟩

theorem regularRank {F R B : Graph V} {k n : Nat} (o : Old F R B)
    (s : Regular F R B n k) (hk : 3 ≤ k) (hn : 2*k ≤ n) : RankTest F (n-2) := by
  by_cases h : ∃ z, z ∈ s.p.u ∧ ¬ Access B s.p.x z
  · obtain ⟨z,mz,no⟩ := h
    obtain ⟨d,e,t,md,me,de,_,_,edge⟩ := s.closedPart z mz no
    obtain ⟨x,mx,_⟩ := fresh (bans := []) s.p.nx (by rw [s.p.lx]; simp; omega)
    have bc := blockedCross o s.toSShape mz no
    apply typeIIrank s.p.u s.p.nu (by rw [s.p.lu]; omega) x ((s.p.mem _).mp mx)
      z t d e md me de
    intro i j f
    by_cases mi : i ∈ s.p.u
    · by_cases mj : j ∈ s.p.u
      · exact .inr (edge i j mi mj f).symm
      obtain ⟨ri,bi⟩ := (o.2.2.2 _ _).mp f
      exact False.elim ((bc j ((s.p.mem _).mpr mj)).2 i mi
        ((o.2.2.2 _ _).mpr ⟨o.1.2 _ _ ri,o.2.1.2 _ _ bi⟩))
    exact .inl ⟨mi,fun mj => (bc i ((s.p.mem _).mpr mi)).2 j mj f⟩
  obtain ⟨⟨d,e,edge⟩,f,sep,inv⟩ := s.openPart
    (fun i mi => Classical.byContradiction fun no => h ⟨i,mi,no⟩)
  exact afterOne d e ⟨f,s.p.u,fun i j t => inv i j t.1
    (fun m => t.2 (edge i j m.1 m.2 t.1)),s.p.nu,sep,by have := s.p.lu; omega⟩
end A5

/-! ## Tests -/
namespace A5
variable {V : Type} [DecidableEq V]
set_option linter.unusedSectionVars false
set_option grind.warning false
set_option maxHeartbeats 1400000

def Supported (G : Graph V) (l : List V) := ∀ i j, G i j → i ∈ l ∧ j ∈ l
def ConnectedOn (G : Graph V) (l : List V) :=
  ∀ f, Invariant G f → ∀ i j, i ∈ l → j ∈ l → f i = f j

def TestA (F : Graph V) (k : Nat) :=
  ∃ (a b : V) (l : List V), Bridge F a b ∧ l.Nodup ∧ l.length = k ∧
    Supported (dropEdge F a b) l ∧ ConnectedOn (dropEdge F a b) l

/-- Orient one of the two distinct exterior edges toward its shared endpoint,
    if there is one. Its first endpoint is then off the other edge. -/
def TestB (F : Graph V) (k : Nat) :=
  ∃ (z t d e : V) (l : List V), l.Nodup ∧ l.length = k-1 ∧
    z ∉ l ∧ t ∉ l ∧ d ∉ l ∧ e ∉ l ∧ z ≠ d ∧ z ≠ e ∧ F z t ∧ F d e ∧
    Supported (dropEdge (dropEdge F z t) d e) l ∧
    ConnectedOn (dropEdge (dropEdge F z t) d e) l

theorem outside (H : Host V) {l : List V} (nd : l.Nodup) :
    ∃ w : List V, w.Nodup ∧ w.length + l.length = H.all.length ∧
      ∀ i, i ∈ w ↔ i ∉ l := by
  let w := H.all.filter (fun i => !(decide (i ∈ l)))
  exact ⟨w,H.nd.sublist List.filter_sublist,by
    have len := cutLength H.all (fun i => decide (i ∈ l))
    have iff : ∀ i, i ∈ H.all.filter (fun i => decide (i ∈ l)) ↔ i ∈ l := by
      intro i; simp [H.full]
    have h₁ := size_le nd (w := H.all.filter (fun i => decide (i ∈ l)))
      (fun i hi => (iff _).mpr hi)
    have h₂ := size_le (H.nd.sublist (List.filter_sublist (p := fun i => decide (i ∈ l))))
      (w := l) (fun i hi => (iff _).mp hi)
    unfold w; omega,by intro i; simp [w,H.full]⟩

theorem blockCount (H : Host V) {G : Graph V} {l : List V} {q : Nat}
    (nd : l.Nodup) (len : H.all.length+1 = q+l.length) (big : 0 < l.length)
    (sub : Supported G l) :
    Wide G q ∧ (¬ Wide G (q+1) → ConnectedOn G l) := by
  obtain ⟨w,nw,lw,mw⟩ := outside H nd
  obtain ⟨a,ha,_⟩ := fresh (bans := []) nd big
  have wn : ∀ i, i ∈ l → i ∉ w := fun i hi h => (mw i).mp h hi
  have na := List.nodup_cons.mpr ⟨wn a ha,nw⟩
  constructor
  · let f := fun i => if i ∈ l then a else i
    have fix : ∀ i, i ∈ a::w → f i = i := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · simp [f]
      exact if_neg ((mw _).mp h)
    exact ⟨f,a::w,fun i j e => by simp [f,(sub i j e).1,(sub i j e).2],na,
      fun i mi j mj eq => by rwa [fix i mi,fix j mj] at eq,by simp; omega⟩
  intro no f inv i j mi mj
  apply Classical.byContradiction
  intro ne
  apply no
  let g := fun x => if x ∈ l then (if f x = f i then i else j) else x
  have fix : ∀ x, x ∈ i::j::w → g x = x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · simp [g,mi]
    rcases List.mem_cons.mp h with rfl|h
    · simp [g,mj,Ne.symm ne]
    exact if_neg ((mw _).mp h)
  have ij : i ≠ j := fun h => ne (congrArg f h)
  exact ⟨g,i::j::w,fun x y e => by simp [g,(sub x y e).1,(sub x y e).2,inv _ _ e],
    by simp [ij,wn _ mi,wn _ mj,nw],fun x mx y my eq => by rwa [fix x mx,fix y my] at eq,
    by simp; omega⟩

theorem unchanged {G : Graph V} {a b : V} (sg : Simple G) (no : ¬G a b) :
    dropEdge G a b = G := by
  funext i j
  apply propext
  refine ⟨fun e => e.1,fun e => ⟨e,?_⟩⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact no e
  exact no (sg.2 _ _ e)

theorem swapDrop (G : Graph V) (a b c d : V) :
    dropEdge (dropEdge G a b) c d = dropEdge (dropEdge G c d) a b := by
  funext i j
  apply propext
  unfold dropEdge
  grind

theorem tightTwo (H : Host V) {F : Graph V} (sf : Simple F) {n k : Nat}
    (hk : 3 ≤ k) (_hn : 2*k ≤ n) (order : H.all.length = n-1 + (k-1))
    (high : ¬Wide F (n-1)) {l : List V} (nd : l.Nodup) (len : l.length = k-1)
    {z t d e : V} (sub : Supported (dropEdge (dropEdge F z t) d e) l) :
    F z t ∧ F d e ∧ ConnectedOn (dropEdge (dropEdge F z t) d e) l := by
  obtain ⟨wide,conn⟩ := blockCount (q := n-1+1) H nd (by omega) (by omega) sub
  refine ⟨?_,?_,conn (fun h => high (lostAtMostOne (lostAtMostOne h)))⟩
  · apply Classical.byContradiction
    intro no
    rw [unchanged sf no] at wide
    exact high (lostAtMostOne wide)
  apply Classical.byContradiction
  intro no
  rw [swapDrop,unchanged sf no] at wide
  exact high (lostAtMostOne wide)

theorem toTests (H : Host V) {F : Graph V} (sf : Simple F) {n k : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = n-1 + (k-1))
    (high : ¬Wide F (n-1)) (h : Witness F n k) : TestA F k ∨ TestB F k := by
  obtain ⟨p,z,d,e,t,block,mz,cross,spare,off⟩ := h
  have lx := p.lx
  have ux := fun i => (p.mem i).mp
  cases block with
  | false =>
    have sub : Supported (dropEdge F d e) (z::p.x) := by
      intro i j f
      by_cases mi : i ∈ p.u
      · by_cases mj : j ∈ p.u
        · exact False.elim (f.2 ((spare i j mi mj f.1).resolve_right (by simp)))
        have m := (p.mem _).mpr mj
        exact ⟨List.mem_cons.mpr (.inl (cross j i m mi (sf.2 _ _ f.1)).1),
          List.mem_cons_of_mem _ m⟩
      have m := (p.mem _).mpr mi
      refine ⟨List.mem_cons_of_mem _ m,?_⟩
      by_cases mj : j ∈ p.u
      · exact List.mem_cons.mpr (.inl (cross i j m mj f.1).1)
      exact List.mem_cons_of_mem _ ((p.mem _).mpr mj)
    have nd := List.nodup_cons.mpr ⟨fun h => ux z h mz,p.nx⟩
    have len : (z::p.x).length = k := by simp; omega
    obtain ⟨w,c⟩ := blockCount (q := n-1) H nd (by omega) (by omega) sub
    have f : F d e := by
      apply Classical.byContradiction
      intro no
      rw [unchanged sf no] at w
      exact high w
    exact .inl ⟨d,e,_,newBridge f high w,nd,len,sub,c (fun h => high (lostAtMostOne h))⟩
  | true =>
    have sub : Supported (dropEdge (dropEdge F z t) d e) p.x := by
      intro i j f
      by_cases mi : i ∈ p.u
      · by_cases mj : j ∈ p.u
        · rcases spare i j mi mj f.1.1 with h|h
          · exact False.elim (f.2 h)
          exact False.elim (f.1.2 h.2)
        have bad := (cross j i ((p.mem _).mpr mj) mi (sf.2 _ _ f.1.1)).2
        contradiction
      have m := (p.mem _).mpr mi
      exact ⟨m,(p.mem _).mpr (fun mj => Bool.noConfusion (cross i j m mj f.1.1).2)⟩
    obtain ⟨zt,de,con⟩ := tightTwo H sf hk hn order high p.nx lx sub
    have nt : t ∉ p.x := fun mt => Bool.noConfusion (cross t z mt mz (sf.2 _ _ zt)).2
    -- A redundant second pair lying inside X would leave only one exterior edge.
    have ud : d ∈ p.u := by
      apply Classical.byContradiction
      intro no
      have me : e ∈ p.x := (p.mem _).mpr (fun me =>
        Bool.noConfusion (cross d e ((p.mem _).mpr no) me de).2)
      have sub' : Supported (dropEdge F z t) p.x := by
        intro i j f
        by_cases pair : Pair d e i j
        · have md := (p.mem _).mpr no
          unfold Pair at pair; grind
        exact sub i j ⟨f,pair⟩
      have w := (blockCount (q := n-1+1) H p.nx (by omega) (by omega) sub').1
      exact high (lostAtMostOne w)
    have ne : e ∉ p.x := fun m => Bool.noConfusion (cross e d m ud (sf.2 _ _ de)).2
    exact .inr ⟨z,t,d,e,p.x,p.nx,lx,fun h => ux _ h mz,nt,fun h => ux _ h ud,ne,
      (off rfl).1,(off rfl).2,zt,de,sub,con⟩

theorem splitWith (H : Host V) {n k : Nat} (order : H.all.length = n-1 + (k-1))
    {l : List V} (nd : l.Nodup) (len : l.length = k-1) :
    ∃ p : Split V (n-1) (k-1), p.x = l := by
  obtain ⟨w,nw,lw,mw⟩ := outside H nd
  exact ⟨⟨w,l,by omega,len,nw,nd,by intro i; simp [mw]⟩,rfl⟩

theorem fromTests (H : Host V) {F : Graph V} (sf : Simple F) {n k : Nat}
    (hk : 3 ≤ k) (order : H.all.length = n-1 + (k-1))
    (tests : TestA F k ∨ TestB F k) : Witness F n k := by
  rcases tests with ⟨a,b,l,⟨_,f,inv,ne⟩,nd,len,sub,con⟩|
    ⟨z,t,d,e,l,nd,len,nz,nt,nd',ne,zd,ze,_,_,sub,_⟩
  · obtain ⟨z,mz,na,nb⟩ : ∃ z, z ∈ l ∧ a ∉ l.erase z ∧ b ∉ l.erase z := by
      by_cases ma : a ∈ l
      · have mb : b ∉ l := fun mb => ne (con f inv _ _ ma mb)
        exact ⟨a,ma,nd.not_mem_erase,fun h => mb (List.mem_of_mem_erase h)⟩
      by_cases mb : b ∈ l
      · exact ⟨b,mb,fun h => ma (List.mem_of_mem_erase h),nd.not_mem_erase⟩
      obtain ⟨u,mu,_⟩ := fresh (bans := []) nd (by simp; omega)
      exact ⟨u,mu,fun h => ma (List.mem_of_mem_erase h),fun h => mb (List.mem_of_mem_erase h)⟩
    obtain ⟨p,px⟩ := splitWith H order (nd.erase z) (by rw [List.length_erase_of_mem mz,len])
    have mem : ∀ i, i ∈ p.x ↔ i ≠ z ∧ i ∈ l := by intro i; rw [px,nd.mem_erase_iff]
    have root : ∀ i, i ∈ p.u → i ∈ l → i = z := by
      intro i mi hi
      exact Classical.byContradiction (fun no => (p.mem _).mp ((mem i).mpr ⟨no,hi⟩) mi)
    refine ⟨p,z,a,b,z,false,?_,?_,?_,by simp⟩
    · exact Classical.byContradiction (fun no => ((mem z).mp ((p.mem z).mpr no)).1 rfl)
    · intro i j mi mj e
      rw [px] at mi
      have nf : ¬Pair a b i j := by unfold Pair; grind
      exact ⟨root j mj (sub i j ⟨e,nf⟩).2,rfl⟩
    intro i j mi mj e
    left
    apply Classical.byContradiction
    intro no
    obtain ⟨il,jl⟩ := sub i j ⟨e,no⟩
    have ij := (root i mi il).trans (root j mj jl).symm
    subst j
    exact sf.1 i e
  obtain ⟨p,px⟩ := splitWith H order nd len
  have mem : ∀ i, i ∈ p.u → i ∉ l := by
    intro i mi il; exact (p.mem i).mp (px.symm ▸ il) mi
  refine ⟨p,z,d,e,t,true,?_,?_,?_,fun _ => ⟨zd,ze⟩⟩
  · exact Classical.byContradiction fun no => nz (px ▸ (p.mem _).mpr no)
  · intro i j mi mj f
    rw [px] at mi
    have p₁ : ¬Pair z t i j := by unfold Pair; grind
    have p₂ : ¬Pair d e i j := by unfold Pair; grind
    exact False.elim (mem _ mj (sub _ _ ⟨⟨f,p₁⟩,p₂⟩).2)
  intro i j mi _ f
  by_cases p₁ : Pair z t i j
  · exact .inr ⟨rfl,p₁⟩
  exact .inl (Classical.byContradiction fun no => mem _ mi (sub _ _ ⟨⟨f,p₁⟩,no⟩).1)

theorem testsIff (H : Host V) {F : Graph V} (sf : Simple F) {n k : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = n-1 + (k-1))
    (high : ¬Wide F (n-1)) : Middle F n k ↔ TestA F k ∨ TestB F k :=
  ⟨fun h => toTests H sf hk hn order high (h.resolve_left high),
   fun h => .inr (fromTests H sf hk order h)⟩
end A5

/-! ## Result -/
namespace A5
variable {V : Type} [DecidableEq V]
set_option linter.unusedSectionVars false
set_option grind.warning false
set_option maxHeartbeats 1400000

def Feasible (F : Graph V) (n k : Nat) := ∃ R B, Safe F R B n (2*k)

theorem forgetStar {F R B : Graph V} {n k : Nat} (z : V) (o : Old F R B)
    {r b : List V} (ext : Extension R B n k r b) : Safe F R B n (2*k) := by
  have old : ∀ (G : Graph V) (l : List V) (t : Nat),
      ¬ Nonempty (Cycle (adjoin G l) t) → ¬ Nonempty (Cycle G t) := by
    rintro G l t no ⟨c⟩
    apply no
    let f := fun i : Option V => some (c.next (i.getD z))
    let g := fun i : Option V => some (c.prev (i.getD z))
    have nd : (c.s.map some).Nodup := List.pairwise_map.mpr (c.nd.imp (by simp))
    refine ⟨⟨c.s.map some,nd,by simp [c.len],f,g,?_,?_,?_,?_,?_⟩⟩
    · intro i mi
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mi
      exact List.mem_map_of_mem (c.inside _ mx)
    · intro i mi
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mi
      simpa [g,f] using c.inv _ mx
    · intro i mi
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mi
      simpa [g,f] using c.diff _ mx
    · intro i mi
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mi
      exact c.edge _ mx
    intro a P step i mi ia pi j mj ja
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mi
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mj
    cases a with
    | some a =>
      exact c.cut a (fun t => P (some t)) (fun t mt ne ne' =>
        step _ (List.mem_map_of_mem mt) (by simpa) (by simpa [f]))
        x mx (by simpa using ia) pi y my (by simpa using ja)
    | none =>
      -- Use the same support, by propagating on the original cycle.
      have same := oneCross c (fun t => P (some t)) x x (fun i hi =>
        .inl (step _ (List.mem_map_of_mem hi) (by simp) (by simp [f])))
      exact (same _ mx _ my).mp pi
  exact ⟨o.1,o.2.1,o.2.2.1,o.2.2.2,old _ _ _ ext.2.1,old _ _ _ ext.2.2⟩

theorem zeroStar {G : Graph V} {n : Nat} (z : V)
    (h : ¬ Nonempty (Cycle G n)) : ¬ Nonempty (Cycle (adjoin G []) n) := by
  rintro ⟨c⟩
  have no : none ∉ c.s := by
    intro m
    have e := c.edge none m
    cases t : c.next none <;> simp [t,adjoin] at e
  let f := fun i : Option V => i.getD z
  have fix : ∀ i, i ∈ c.s → some (f i) = i := by
    intro i mi; cases i <;> simp_all [f]
  have nd : (c.s.map f).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp_of_mem (fun hi hj ne eq => ne
      ((fix _ hi).symm.trans ((congrArg some eq).trans (fix _ hj)))) c.nd)
  apply h
  let g := fun i => f (c.next (some i))
  let u := fun i => f (c.prev (some i))
  have into : ∀ i, i ∈ c.s.map f → some i ∈ c.s := by
    intro i hi
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp hi
    rwa [fix x mx]
  have step : ∀ i, i ∈ c.s.map f → some (g i) = c.next (some i) :=
    fun i hi => fix _ (c.inside _ (into i hi))
  refine ⟨⟨c.s.map f,nd,by simp [c.len],g,u,?_,?_,?_,?_,?_⟩⟩
  · exact fun i hi => List.mem_map_of_mem (c.inside _ (into i hi))
  · intro i hi
    unfold u
    rw [step _ hi,c.inv _ (into i hi)]
    rfl
  · intro i hi eq
    obtain ⟨j,mj,ej⟩ := incoming c _ (into i hi)
    have back : some (u i) = c.prev (some i) := by
      unfold u
      rw [←ej,c.inv _ mj,fix _ mj]
    exact c.diff _ (into i hi) ((step _ hi).symm.trans ((congrArg some eq).trans back))
  · intro i hi
    have e := c.edge (some i) (into i hi)
    rw [←step i hi] at e
    exact e
  intro a P go i mi ia pi j mj ja
  apply c.cut (some a) (fun t => P (f t)) _ (some i) (into i mi) (by simpa)
    pi (some j) (into j mj) (by simpa)
  intro x mx ne ne'
  have mm : f x ∈ c.s.map f := List.mem_map_of_mem mx
  have eq : g (f x) = f (c.next x) := by unfold g; rw [fix x mx]
  change P (f x) ↔ P (f (c.next x))
  rw [←eq]
  apply go _ mm
  · intro e; exact ne ((fix x mx).symm.trans (congrArg some e))
  intro e
  have ee := step _ mm
  rw [fix _ mx,e] at ee
  exact ne' ee.symm

theorem feasibleIffStar {F : Graph V} {n k : Nat} (z : V) :
    Feasible F n k ↔ ∃ d, Attains F n (2*k) d := by
  constructor
  · rintro ⟨R,B,sr,sb,c,e,hr,hb⟩
    exact ⟨0,R,B,[],[],sr,sb,c,e,by simp,rfl,zeroStar z hr,zeroStar z hb⟩
  rintro ⟨_,R,B,r,b,sr,sb,c,e,nd,hr',hr,hb⟩
  exact ⟨R,B,forgetStar z ⟨sr,sb,c,e⟩ (r := r) (b := b) ⟨nd,hr,hb⟩⟩

def Structured (F R B : Graph V) (n k : Nat) :=
  (n%2 = 1 ∧ n ≤ 3*k ∧ Nonempty (TShape R B k)) ∨
  ((n%2 = 0 ∨ 3*k ≤ n) ∧
    (Nonempty (Regular F R B n k) ∨ (n = 2*k ∧ Nonempty (Regular F B R n k))))

def Classification (F : Graph V) (n k : Nat) :=
  ∀ R B, Safe F R B n (2*k) → Structured F R B n k

def Bound (F : Graph V) (n k d : Nat) :=
  RankTest F (n-2) ∧ d ≤ k+2 ∧ (k+2 ≤ d → SmallSupport F (n-1)) ∧
    (k+1 ≤ d → Middle F n k)

theorem regBound {F R B : Graph V} {k n : Nat} (o : Old F R B)
    (s : Regular F R B n k) (hk : 3 ≤ k) (hn : 2*k ≤ n) {r b : List V}
    (ext : Extension R B n k r b) : Bound F n k (r ++ b).length :=
  ⟨regularRank o s hk hn,(upperSupport o s.toSShape hk hn ext).1,
   (upperSupport o s.toSShape hk hn ext).2,middleNecessary o s hk hn ext⟩

theorem boundOfStructure {F : Graph V} {k n d : Nat} (z : V)
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (cl : Classification F n k)
    (att : Attains F n (2*k) d) :
    (n%2 = 1 ∧ n ≤ 3*k ∧ Single F ∧ d ≤ 2*k) ∨
      ((n%2 = 0 ∨ 3*k ≤ n) ∧ Bound F n k d) := by
  obtain ⟨R,B,r,b,sr,sb,c,e,nd,rfl,hr,hb⟩ := att
  have o : Old F R B := ⟨sr,sb,c,e⟩
  have ext : Extension R B n k r b := ⟨nd,hr,hb⟩
  rcases cl R B (forgetStar z o ext) with ⟨odd,hi,⟨t⟩⟩|⟨range,h⟩
  · obtain ⟨p,red,blue⟩ := tPairs o t odd hk hn hi
    exact .inl ⟨odd,hi,tSingle o t,balancedUpper p hk z nd hr hb red blue⟩
  right
  refine ⟨range,?_⟩
  rcases h with ⟨s⟩|⟨eq,⟨s⟩⟩
  · obtain ⟨s⟩ := s; exact regBound o s hk hn ext
  subst n
  have rev : Old F B R := ⟨sb,sr,fun i j h => (c i j h).symm,fun i j => (e i j).trans and_comm⟩
  obtain ⟨nr,nb,dis⟩ := List.pairwise_append.mp nd
  have flip : Extension B R (2*k) k b r :=
    ⟨List.pairwise_append.mpr ⟨nb,nr,fun i hi j hj => Ne.symm (dis j hj i hi)⟩,hb,hr⟩
  have bd := regBound rev s hk hn flip
  rwa [List.length_append,Nat.add_comm,←List.length_append] at bd

/-- The balanced range including the odd boundary when F has at most one edge. -/
theorem balancedResult (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (odd : n%2 = 1) (_hi : n ≤ 3*k)
    (order : H.all.length = 4*k-2) (cl : Classification F n k) :
    (n < 3*k → (Feasible F n k ↔ Single F)) ∧
      (Single F → Maximum F n (2*k) (2*k)) := by
  obtain ⟨z,_,_⟩ := fresh (bans := []) H.nd (by simp; omega)
  have sharp : Single F → Maximum F n (2*k) (2*k) := by
    intro h
    obtain ⟨p,a,b,ha,hb,w⟩ := singleSplit H sf hk order h
    refine ⟨balancedStar sf odd hk p a b ha hb w,?_⟩
    intro d att
    rcases boundOfStructure z hk hn cl att with h|⟨_,_,le,_⟩
    · exact h.2.2.2
    omega
  refine ⟨?_,sharp⟩
  intro lt
  rw [feasibleIffStar z]
  refine ⟨?_,fun h => ⟨_,(sharp h).1⟩⟩
  rintro ⟨d,att⟩
  rcases boundOfStructure z hk hn cl att with h|⟨h,_⟩
  · exact h.2.2.1
  omega

def Tiers (F : Graph V) (n k : Nat) :=
  (SmallSupport F (n-1) → Maximum F n (2*k) (k+2)) ∧
  (¬ SmallSupport F (n-1) →
    (Wide F (n-1) → Maximum F n (2*k) (k+1)) ∧
    (¬ Wide F (n-1) →
      ((TestA F k ∨ TestB F k) → Maximum F n (2*k) (k+1)) ∧
      (¬ (TestA F k ∨ TestB F k) → Maximum F n (2*k) k)))

theorem rankFromBounds (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = n-1 + (k-1))
    (bound : ∀ d, Attains F n (2*k) d → Bound F n k d) :
    (Feasible F n k ↔ RankTest F (n-2)) ∧ (RankTest F (n-2) → Tiers F n k) := by
  obtain ⟨z,_,_⟩ := fresh (bans := []) H.nd (by simp; omega)
  constructor
  · refine ⟨?_,feasibleOfRank H sf hk hn order⟩
    intro h
    obtain ⟨d,att⟩ := (feasibleIffStar z).mp h
    exact (bound d att).1
  intro rank
  refine ⟨fun small => ⟨topStar H sf hk hn order small,fun d a => (bound d a).2.1⟩,?_⟩
  intro large
  have mid : Middle F n k → Maximum F n (2*k) (k+1) := by
    refine fun h => ⟨middleStar H sf hk hn order h,?_⟩
    intro d att
    have no : ¬ k+2 ≤ d := fun le => large ((bound d att).2.2.1 le)
    omega
  refine ⟨fun w => mid (.inl w),?_⟩
  intro high
  have iff' := testsIff H sf hk hn order high
  refine ⟨fun h => mid (iff'.mpr h),?_⟩
  intro no
  refine ⟨rankStar H sf hk hn order rank,?_⟩
  intro d att
  have bad : ¬ k+1 ≤ d := fun le => no (iff'.mp ((bound d att).2.2.2 le))
  omega

/-- All four rows of the degree formula outside the balanced override. -/
theorem rankResult (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = n-1 + (k-1))
    (cl : Classification F n k) (other : ¬ (n%2 = 1 ∧ n ≤ 3*k ∧ Single F)) :
    (Feasible F n k ↔ RankTest F (n-2)) ∧ (RankTest F (n-2) → Tiers F n k) := by
  obtain ⟨z,_,_⟩ := fresh (bans := []) H.nd (by simp; omega)
  have bound : ∀ d, Attains F n (2*k) d → Bound F n k d := by
    intro d att
    rcases boundOfStructure z hk hn cl att with ⟨odd,hi,h,_⟩|h
    · exact False.elim (other ⟨odd,hi,h⟩)
    exact h.2
  exact rankFromBounds H sf hk hn order bound
end A5

/-! ## Structure -/
namespace A5
variable {V : Type} [DecidableEq V]
set_option linter.unusedSectionVars false
set_option grind.warning false
set_option maxHeartbeats 1400000

/-- Finite walks, including walks of length zero. -/
inductive Walk (G : Graph V) (x : V) : V → Prop
  | refl : Walk G x x
  | step {y z : V} : Walk G x y → G y z → Walk G x z

theorem Walk.concat {G : Graph V} {x y z : V} (h : Walk G x y) (t : Walk G y z) :
    Walk G x z := by
  induction t with
  | refl => exact h
  | step _ e ih => exact .step ih e

theorem Walk.flip {G : Graph V} (sg : Simple G) {x y : V} (h : Walk G x y) :
    Walk G y x := by
  induction h with
  | refl => exact .refl
  | step _ e ih => exact Walk.concat (.step .refl (sg.2 _ _ e)) ih

theorem Walk.same {G : Graph V} {f : V → V} (inv : Invariant G f) {x y : V}
    (h : Walk G x y) : f x = f y := by
  induction h with
  | refl => rfl
  | step _ e ih => exact ih.trans (inv _ _ e)

/-- One representative for each walk component. -/
theorem labels {G : Graph V} (sg : Simple G) :
    ∃ f, Invariant G f ∧ ∀ i j, f i = f j ↔ Walk G i j := by
  classical
  let P := fun (s : V → Prop) => ∃ i, s i
  let pickOne := fun s (h : P s) => Classical.choose h
  let f := fun i => pickOne (Walk G i) ⟨i,.refl⟩
  have ok : ∀ i, Walk G i (f i) := fun i =>
    Classical.choose_spec (show P (Walk G i) from ⟨i,.refl⟩)
  have eq : ∀ i j, Walk G i j → f i = f j := by
    intro i j h
    have e : Walk G i = Walk G j := by
      funext t
      exact propext ⟨fun a => (h.flip sg).concat a,fun a => h.concat a⟩
    unfold f
    exact (show ∀ s t, ∀ p : P s, ∀ q : P t, s = t → pickOne s p = pickOne t q from
      by rintro s _ p q rfl; rfl) _ _ _ _ e
  exact ⟨f,fun i j e => eq i j (.step .refl e),fun i j =>
    ⟨fun e => (ok i).concat (by rw [e]; exact (ok j).flip sg),eq i j⟩⟩

theorem connectedIff {G : Graph V} (sg : Simple G) (l : List V) :
    ConnectedOn G l ↔ ∀ i j, i ∈ l → j ∈ l → Walk G i j := by
  obtain ⟨f,inv,iff'⟩ := labels sg
  exact ⟨fun h i j mi mj => (iff' i j).mp (h f inv i j mi mj),
    fun h _ g i j mi mj => (h i j mi mj).same g⟩

theorem wideIff {G : Graph V} (sg : Simple G) (t : Nat) :
    Wide G t ↔ ∃ l : List V, l.Nodup ∧ t ≤ l.length ∧
      ∀ i j, i ∈ l → j ∈ l → Walk G i j → i = j := by
  constructor
  · rintro ⟨f,l,inv,nd,sep,len⟩
    exact ⟨l,nd,len,fun i j mi mj h => sep i mi j mj (h.same inv)⟩
  rintro ⟨l,nd,len,h⟩
  obtain ⟨f,inv,iff'⟩ := labels sg
  exact ⟨f,l,inv,nd,fun i mi j mj e => h i j mi mj ((iff' i j).mp e),len⟩

theorem simpleDrop {G : Graph V} (sg : Simple G) (a b : V) : Simple (dropEdge G a b) :=
  ⟨fun i e => sg.1 _ e.1,fun i j e => ⟨sg.2 _ _ e.1,fun h =>
    e.2 (by unfold Pair at *; grind)⟩⟩

theorem bridgeIff {G : Graph V} (sg : Simple G) (a b : V) :
    Bridge G a b ↔ G a b ∧ ¬Walk (dropEdge G a b) a b := by
  constructor
  · rintro ⟨e,f,inv,ne⟩
    exact ⟨e,fun h => ne (h.same inv)⟩
  rintro ⟨e,no⟩
  obtain ⟨f,inv,iff'⟩ := labels (simpleDrop sg a b)
  exact ⟨e,f,inv,fun h => no ((iff' _ _).mp h)⟩

def Induced (G : Graph V) (l : List V) : Graph V :=
  fun i j => i ∈ l ∧ j ∈ l ∧ G i j

def TypeI (R B : Graph V) {q m : Nat} (p : Split V q m) :=
  (∃ c d, ∀ i j, i ∈ p.u → j ∈ p.u → B i j → Pair c d i j) ∧
  ∀ x y i j, x ∈ p.x → y ∈ p.x → i ∈ p.u → j ∈ p.u →
    R x i → R y j → Walk (Induced R p.x) x y → i = j

def TypeII (B : Graph V) {q m : Nat} (p : Split V q m) :=
  ∃ z, z ∈ p.u ∧ ¬ Access B p.x z ∧
    (∃ t, ∀ i, i ∈ p.u → B z i → i = t) ∧
    (∃ d e, ∀ i j, i ∈ p.u → j ∈ p.u → i ≠ z → j ≠ z → B i j → Pair d e i j)

theorem labelsOfI {F R B : Graph V} {q m : Nat} {p : Split V q m}
    (o : Old F R B) (h : TypeI R B p) : OpenCase F p := by
  classical
  obtain ⟨⟨c,d,w⟩,touch⟩ := h
  have sr : Simple (Induced R p.x) := ⟨fun i e => o.1.1 _ e.2.2,
    fun i j e => ⟨e.2.1,e.1,o.1.2 _ _ e.2.2⟩⟩
  let A := fun x i => i ∈ p.u ∧ ∃ y, y ∈ p.x ∧ R y i ∧ Walk (Induced R p.x) x y
  have uniq : ∀ x i j, A x i → A x j → i = j := by
    rintro x i j ⟨mi,y,my,e,h⟩ ⟨mj,z,mz,g,t⟩
    exact touch y z i j my mz mi mj e g ((h.flip sr).concat t)
  let root := fun x => if h : ∃ i, A x i then Classical.choose h else c
  have fixed : ∀ x i, A x i → root x = i := by
    intro x i h
    have a : ∃ j, A x j := ⟨_,h⟩
    simp only [root,dif_pos a]
    exact uniq _ _ _ (Classical.choose_spec a) h
  let f := fun i => if i ∈ p.u then i else root i
  refine ⟨⟨c,d,fun i j mi mj e => w _ _ mi mj ((o.2.2.2 _ _).mp e).2⟩,f,?_,?_⟩
  · intro i mi j mj eq
    simpa [f,mi,mj] using eq
  intro i j e no
  have r := ((o.2.2.2 _ _).mp e).1
  by_cases mi : i ∈ p.u
  · have mj : j ∉ p.u := fun t => no ⟨mi,t⟩
    simp [f,mi,mj,fixed j i ⟨mi,j,(p.mem _).mpr mj,o.1.2 _ _ r,.refl⟩]
  by_cases mj : j ∈ p.u
  · simp [f,mi,mj,fixed i j ⟨mj,i,(p.mem _).mpr mi,r,.refl⟩]
  have step : Walk (Induced R p.x) i j :=
    .step .refl ⟨(p.mem _).mpr mi,(p.mem _).mpr mj,r⟩
  have trans : ∀ x y t, Walk (Induced R p.x) x y → A y t → A x t := by
    rintro x y t h ⟨mt,z,mz,g,v⟩
    exact ⟨mt,z,mz,g,h.concat v⟩
  simp only [f,if_neg mi,if_neg mj]
  by_cases use : ∃ t, A i t
  · obtain ⟨t,ht⟩ := use
    rw [fixed _ _ ht,fixed _ _ (trans _ _ _ (step.flip sr) ht)]
  have no' : ¬∃ t, A j t := fun ⟨t,ht⟩ => use ⟨t,trans _ _ _ step ht⟩
  simp [root,use,no']

theorem closedOfSlots {F R B : Graph V} {q m : Nat} {p : Split V q m} {z : V}
    (o : Old F R B) (big : 3 ≤ q) (mz : z ∈ p.u)
    (through : ∃ t, ∀ i, i ∈ p.u → B z i → i = t)
    (away : ∃ d e, ∀ i j, i ∈ p.u → j ∈ p.u → i ≠ z → j ≠ z → B i j → Pair d e i j) :
    ClosedCase F p z := by
  obtain ⟨t,ht⟩ := through
  obtain ⟨d,e,he⟩ := away
  obtain ⟨a,b,ma,mb,ab,za,zb,h⟩ : ∃ a b, a ∈ p.u ∧ b ∈ p.u ∧ a ≠ b ∧
      z ≠ a ∧ z ≠ b ∧ ∀ i j, i ∈ p.u → j ∈ p.u → i ≠ z → j ≠ z → B i j → Pair a b i j := by
    by_cases ex : ∃ i j, i ∈ p.u ∧ j ∈ p.u ∧ i ≠ z ∧ j ≠ z ∧ B i j
    · obtain ⟨i,j,mi,mj,iz,jz,g⟩ := ex
      have ij : i ≠ j := by rintro rfl; exact o.2.1.1 _ g
      have pair := he i j mi mj iz jz g
      refine ⟨i,j,mi,mj,ij,Ne.symm iz,Ne.symm jz,?_⟩
      intro x y mx my xz yz f
      have v := he x y mx my xz yz f
      unfold Pair at pair v ⊢; grind
    obtain ⟨a,b,ma,mb,ab⟩ := twoRoots (p.nu.erase z)
      (by rw [List.length_erase_of_mem mz,p.lu]; omega)
    obtain ⟨az,ma⟩ := p.nu.mem_erase_iff.mp ma
    obtain ⟨bz,mb⟩ := p.nu.mem_erase_iff.mp mb
    exact ⟨a,b,ma,mb,ab,Ne.symm az,Ne.symm bz,fun i j mi mj iz jz e =>
      False.elim (ex ⟨i,j,mi,mj,iz,jz,e⟩)⟩
  refine ⟨a,b,t,ma,mb,ab,za,zb,?_⟩
  intro i j mi mj f
  have g := ((o.2.2.2 _ _).mp f).2
  by_cases iz : i = z
  · subst i; exact .inr (.inl ⟨rfl,ht _ mj g⟩)
  by_cases jz : j = z
  · subst j; exact .inr (.inr ⟨ht _ mi (o.2.1.2 _ _ g),rfl⟩)
  exact .inl (h i j mi mj iz jz g)

structure Large (R B : Graph V) (n k : Nat) where
  p : Split V (n-1) (k-1)
  one : ∀ x, x ∈ p.x → ∀ i j, i ∈ p.u → j ∈ p.u → R x i → R x j → i = j
  kind : TypeI R B p ∨ TypeII B p

theorem regularOfDense {F R B : Graph V} {n k : Nat} (o : Old F R B)
    (hk : 3 ≤ k) (hn : 6 ≤ n) (l : Large R B n k) (dense : Dense R l.p.u) :
    Nonempty (Regular F R B n k) := by
  let s : SShape R n k := ⟨l.p,l.one,dense⟩
  refine ⟨⟨s,?_,?_⟩⟩
  · intro all
    rcases l.kind with h|⟨z,mz,no,_⟩
    · exact labelsOfI o h
    exact False.elim (no (all z mz))
  intro z mz no
  change z ∈ l.p.u at mz
  change ¬Access B l.p.x z at no
  apply closedOfSlots o (by omega) mz
  · rcases l.kind with h|⟨v,mv,nv,h,_⟩
    · obtain ⟨c,d,edge⟩ := h.1
      refine ⟨if z = c then d else c,?_⟩
      intro i mi g
      have pair := edge z i mz mi g
      unfold Pair at pair; grind
    have eq : z = v := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨x,hx,_⟩ := fresh (bans := []) l.p.nx (by rw [l.p.lx]; simp; omega)
      exact (crossOfOne o s x hx z v mz mv ne).elim
        (fun e => no ⟨x,hx,e⟩) (fun e => nv ⟨x,hx,e⟩)
    subst v; exact h
  rcases l.kind with h|⟨v,mv,nv,_,h⟩
  · obtain ⟨c,d,edge⟩ := h.1
    exact ⟨c,d,fun i j mi mj _ _ => edge i j mi mj⟩
  have eq : z = v := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨x,hx,_⟩ := fresh (bans := []) l.p.nx (by rw [l.p.lx]; simp; omega)
    exact (crossOfOne o s x hx z v mz mv ne).elim
      (fun e => no ⟨x,hx,e⟩) (fun e => nv ⟨x,hx,e⟩)
  subst v; exact h

theorem regularOfLarge {F R B : Graph V} {n k : Nat} (o : Old F R B)
    (hk : 3 ≤ k) (hn : 8 ≤ n) (l : Large R B n k) : Nonempty (Regular F R B n k) := by
  have miss : ∀ i j, i ∈ l.p.u → j ∈ l.p.u → i ≠ j → ¬R i j → B i j :=
    fun i j _ _ ne no => (o.2.2.1 i j ne).resolve_left no
  have dense : Dense R l.p.u := by
    rcases l.kind with h|⟨z,_,_,⟨t,ht⟩,⟨d,e,he⟩⟩
    · obtain ⟨c,d,w⟩ := h.1
      exact ⟨[(c,d)],by simp [l.p.lu]; omega,fun i j mi mj ne no =>
        ⟨(c,d),by simp,w i j mi mj (miss i j mi mj ne no)⟩⟩
    refine ⟨[(z,t),(d,e)],by simp [l.p.lu]; omega,?_⟩
    intro i j mi mj ne no
    have g := miss i j mi mj ne no
    by_cases iz : i = z
    · subst i; exact ⟨(z,t),by simp,.inl ⟨rfl,ht _ mj g⟩⟩
    by_cases jz : j = z
    · subst j; exact ⟨(z,t),by simp,.inr ⟨ht _ mi (o.2.1.2 _ _ g),rfl⟩⟩
    exact ⟨(d,e),by simp,he i j mi mj iz jz g⟩
  exact regularOfDense o hk (by omega) l dense

/-- The necessity direction of the paper's structural theorem away from (6,6). -/
def PartitionTheorem (F : Graph V) (n k : Nat) :=
  ∀ R B, Safe F R B n (2*k) →
    (n%2 = 1 ∧ n ≤ 3*k ∧ Nonempty (TShape R B k)) ∨
    ((n%2 = 0 ∨ 3*k ≤ n) ∧
      (Nonempty (Large R B n k) ∨ (n = 2*k ∧ Nonempty (Large B R n k))))

theorem classificationOfPartition {F : Graph V} {n k : Nat}
    (hk : 3 ≤ k) (hn : 7 ≤ n) (part : PartitionTheorem F n k) :
    Classification F n k := by
  intro R B safe
  have o : Old F R B := ⟨safe.1,safe.2.1,safe.2.2.1,safe.2.2.2.1⟩
  rcases part R B safe with t|⟨range,h⟩
  · exact .inl t
  have big : 8 ≤ n := by omega
  right
  refine ⟨range,?_⟩
  rcases h with h|⟨eq,⟨l⟩⟩
  · obtain ⟨l⟩ := h
    exact .inl (regularOfLarge o hk big l)
  have rev : Old F B R := ⟨o.2.1,o.1,fun i j h => (o.2.2.1 i j h).symm,
    fun i j => (o.2.2.2 i j).trans and_comm⟩
  exact .inr ⟨eq,regularOfLarge rev hk big l⟩

def CriticalSize (n k : Nat) :=
  if n%2 = 1 then max (n-1+(k-1)) (4*k-2) else n-1+(k-1)

/-- Theorem 1 in the range n ≥ 7, conditional only on the forward structural
    classification for the prescribed intersection. No path or degree
    hypotheses are included in PartitionTheorem. -/
theorem prescribedStar (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (large : 7 ≤ n)
    (order : H.all.length = CriticalSize n k) (part : PartitionTheorem F n k) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) := by
  have cl := classificationOfPartition hk large part
  unfold CriticalSize at order
  constructor
  · rintro ⟨odd,lt⟩
    have ord : H.all.length = 4*k-2 := by rw [if_pos odd] at order; omega
    have res := balancedResult H sf hk hn odd (by omega) ord cl
    exact ⟨res.1 lt,res.2⟩
  intro other
  have ord : H.all.length = n-1+(k-1) := by split at order <;> omega
  by_cases eq : n%2 = 1 ∧ n = 3*k ∧ Single F
  · obtain ⟨odd,bdy,single⟩ := eq
    have sharp := (balancedResult H sf hk hn odd (by omega) (by omega) cl).2 single
    have rank : RankTest F (n-2) := by
      obtain ⟨a,b,all⟩ := single
      exact afterOne a b ⟨id,H.all,fun i j e => False.elim (e.2 (all _ _ e.1)),
        H.nd,fun _ _ _ _ e => e,by omega⟩
    exact ⟨⟨fun _ => rank,feasibleOfRank H sf hk hn ord⟩,fun _ => sharp,
      fun no => False.elim (no ⟨odd,bdy,single⟩)⟩
  have res := rankResult H sf hk hn ord cl (by
    rintro ⟨odd,le,single⟩
    exact eq ⟨odd,by omega,single⟩)
  exact ⟨res.1,fun h => False.elim (eq h),fun _ => res.2⟩
end A5

/-! ## Six -/
namespace A5
variable {V : Type} [DecidableEq V]
set_option linter.unusedSectionVars false
set_option grind.warning false
set_option maxHeartbeats 1500000

theorem pairEdge {R : Graph V} (sr : Simple R) {a b i j : V}
    (p : Pair a b i j) : R a b ↔ R i j := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Iff.rfl
  exact ⟨sr.2 _ _,sr.2 _ _⟩

theorem denseThree {F R B : Graph V} (o : Old F R B)
    (many : ¬Single F) {u : List V} (len : u.length = 5)
    (a b c d x y : V)
    (wild : ∀ i j, F i j → Pair a b i j ∨ Pair c d i j ∨ Pair x y i j)
    (blue : ∀ i j, i ∈ u → j ∈ u → B i j → Pair a b i j ∨ Pair c d i j ∨ Pair x y i j) :
    Dense R u := by
  have force : (R a b ∧ R c d) ∨ (R a b ∧ R x y) ∨ (R c d ∧ R x y) := by
    have f : ∀ i j, F i j →
        (Pair a b i j ∧ R a b) ∨ (Pair c d i j ∧ R c d) ∨ (Pair x y i j ∧ R x y) := by
      intro i j e
      have r := ((o.2.2.2 _ _).mp e).1
      rcases wild _ _ e with p|p|p
      · exact .inl ⟨p,(pairEdge o.1 p).mpr r⟩
      · exact .inr (.inl ⟨p,(pairEdge o.1 p).mpr r⟩)
      exact .inr (.inr ⟨p,(pairEdge o.1 p).mpr r⟩)
    by_cases ab : R a b
    · by_cases cd : R c d
      · exact .inl ⟨ab,cd⟩
      by_cases xy : R x y
      · exact .inr (.inl ⟨ab,xy⟩)
      exact False.elim (many ⟨a,b,fun i j e => by have := f i j e; grind⟩)
    by_cases cd : R c d
    · by_cases xy : R x y
      · exact .inr (.inr ⟨cd,xy⟩)
      exact False.elim (many ⟨c,d,fun i j e => by have := f i j e; grind⟩)
    exact False.elim (many ⟨x,y,fun i j e => by have := f i j e; grind⟩)
  have miss : ∀ i j, i ∈ u → j ∈ u → i ≠ j → ¬R i j →
      (Pair a b i j ∧ ¬ R a b) ∨ (Pair c d i j ∧ ¬ R c d) ∨ (Pair x y i j ∧ ¬ R x y) := by
    intro i j mi mj ne no
    rcases blue i j mi mj ((o.2.2.1 i j ne).resolve_left no) with p|p|p
    · exact .inl ⟨p,fun h => no ((pairEdge o.1 p).mp h)⟩
    · exact .inr (.inl ⟨p,fun h => no ((pairEdge o.1 p).mp h)⟩)
    exact .inr (.inr ⟨p,fun h => no ((pairEdge o.1 p).mp h)⟩)
  rcases force with h|h|h
  · exact ⟨[(x,y)],by simp [len],fun i j mi mj ne no =>
      ⟨(x,y),by simp,by change Pair x y i j; have := miss i j mi mj ne no; grind⟩⟩
  · exact ⟨[(c,d)],by simp [len],fun i j mi mj ne no =>
      ⟨(c,d),by simp,by change Pair c d i j; have := miss i j mi mj ne no; grind⟩⟩
  exact ⟨[(a,b)],by simp [len],fun i j mi mj ne no =>
    ⟨(a,b),by simp,by change Pair a b i j; have := miss i j mi mj ne no; grind⟩⟩

theorem twoList {l : List V} (len : l.length = 2) :
    ∃ x y, ∀ i j, i ∈ l → j ∈ l → i ≠ j → Pair x y i j := by
  match l with
  | [x,y] => exact ⟨x,y,by intro i j hi hj ne; simp at hi hj; unfold Pair; grind⟩
  | [] | [_] | _::_::_::_ => simp at len

theorem sixLarge {F R B : Graph V} (o : Old F R B)
    (many : ¬Single F) (l : Large R B 6 3) : Nonempty (Regular F R B 6 3) := by
  apply regularOfDense o (by decide) (by decide) l
  rcases l.kind with h|⟨z,mz,no,⟨t,ht⟩,⟨d,e,he⟩⟩
  · obtain ⟨a,b,all⟩ := h.1
    exact ⟨[(a,b)],by simp [l.p.lu],fun i j mi mj ne no =>
      ⟨(a,b),by simp,all i j mi mj ((o.2.2.1 _ _ ne).resolve_left no)⟩⟩
  have red : ∀ i, i ∈ l.p.x → R i z := fun i mi =>
    (o.2.2.1 i z (by rintro rfl; exact (l.p.mem _).mp mi mz)).resolve_right
      (fun b => no ⟨i,mi,b⟩)
  have cross : ∀ i j, i ∈ l.p.x → j ∈ l.p.u → F i j → False := by
    intro i j mi mj f
    obtain ⟨r,b⟩ := (o.2.2.2 _ _).mp f
    have eq := l.one i mi j z mj mz r (red _ mi)
    exact no ⟨i,mi,eq ▸ b⟩
  obtain ⟨x,y,xy⟩ := twoList l.p.lx
  have blue : ∀ i j, i ∈ l.p.u → j ∈ l.p.u → B i j →
      Pair z t i j ∨ Pair d e i j ∨ Pair x y i j := by
    intro i j mi mj g
    by_cases iz : i = z
    · subst i; exact .inl (.inl ⟨rfl,ht _ mj g⟩)
    by_cases jz : j = z
    · subst j; exact .inl (.inr ⟨ht _ mi (o.2.1.2 _ _ g),rfl⟩)
    exact .inr (.inl (he _ _ mi mj iz jz g))
  apply denseThree o many l.p.lu z t d e x y _ blue
  intro i j f
  obtain ⟨r,b⟩ := (o.2.2.2 _ _).mp f
  by_cases mi : i ∈ l.p.u
  · by_cases mj : j ∈ l.p.u
    · exact blue _ _ mi mj b
    exact False.elim (cross j i ((l.p.mem _).mpr mj) mi
      ((o.2.2.2 _ _).mpr ⟨o.1.2 _ _ r,o.2.1.2 _ _ b⟩))
  have ix := (l.p.mem _).mpr mi
  by_cases mj : j ∈ l.p.u
  · exact False.elim (cross i j ix mj f)
  exact .inr (.inr (xy _ _ ix ((l.p.mem _).mpr mj) (by rintro rfl; exact o.1.1 _ r)))

/-- Only the consequences of III used by the degree theorem. -/
structure Triple (R B : Graph V) where
  p : Split V 5 2
  one : ∀ x, x ∈ p.x → ∀ i j, i ∈ p.u → j ∈ p.u → R x i → R x j → i = j
  missing : ∀ x, x ∈ p.x → ∃ i, i ∈ p.u ∧ ¬ B x i
  a : V
  b : V
  c : V
  nd : [a,b,c].Nodup
  inside : ∀ i j, i ∈ p.u → j ∈ p.u → B i j → i ∈ [a,b,c] ∧ j ∈ [a,b,c]
  exclude : ∀ x y, x ∈ p.x → y ∈ p.x → R x y →
    ∀ i j, i ∈ [a,b,c] → j ∈ [a,b,c] → ¬R i j

theorem tripleBound (H : Host V) (order : H.all.length = 7) {F R B : Graph V}
    (o : Old F R B) (many : ¬Single F) (t : Triple R B)
    {r b : List V} (ext : Extension R B 6 3 r b) : Bound F 6 3 (r ++ b).length := by
  have pure : ∀ x i, x ∈ t.p.x → i ∈ t.p.u → R x i → ¬B x i := by
    intro x i mx mi r
    obtain ⟨j,mj,no⟩ := t.missing x mx
    have g := (o.2.2.1 x j (by rintro rfl; exact (t.p.mem _).mp mx mj)).resolve_right no
    have eq := t.one x mx i j mi mj r g
    rwa [eq]
  obtain ⟨x,y,xy⟩ := twoList t.p.lx
  have either : ∀ i j, F i j → Pair x y i j ∨ (i ∈ [t.a,t.b,t.c] ∧ j ∈ [t.a,t.b,t.c]) := by
    intro i j f
    obtain ⟨ri,bi⟩ := (o.2.2.2 _ _).mp f
    by_cases mi : i ∈ t.p.u
    · by_cases mj : j ∈ t.p.u
      · exact .inr (t.inside i j mi mj bi)
      exact False.elim (pure _ _ ((t.p.mem _).mpr mj) mi (o.1.2 _ _ ri) (o.2.1.2 _ _ bi))
    have ix := (t.p.mem _).mpr mi
    by_cases mj : j ∈ t.p.u
    · exact False.elim (pure _ _ ix mj ri bi)
    exact .inl (xy _ _ ix ((t.p.mem _).mpr mj) (by rintro rfl; exact o.1.1 _ ri))
  have sub : Supported F [t.a,t.b,t.c] := by
    intro i j f
    by_cases ix : i ∈ t.p.x ∧ j ∈ t.p.x
    · have no := t.exclude _ _ ix.1 ix.2 ((o.2.2.2 _ _).mp f).1
      exact False.elim (many ⟨x,y,fun u v g => (either _ _ g).resolve_right
        (fun h => no u v h.1 h.2 ((o.2.2.2 _ _).mp g).1)⟩)
    obtain ⟨ri,bi⟩ := (o.2.2.2 _ _).mp f
    by_cases mi : i ∈ t.p.u
    · by_cases mj : j ∈ t.p.u
      · exact t.inside _ _ mi mj bi
      exact False.elim (pure _ _ ((t.p.mem _).mpr mj) mi (o.1.2 _ _ ri) (o.2.1.2 _ _ bi))
    have ix' := (t.p.mem _).mpr mi
    have mj : j ∈ t.p.u := Classical.byContradiction fun h => ix ⟨ix',(t.p.mem _).mpr h⟩
    exact False.elim (pure _ _ ix' mj ri bi)
  have wide := (blockCount (q := 5) H t.nd (by simp [order]) (by simp) sub).1
  have tri : ∀ i j, i ∈ [t.a,t.b,t.c] ∧ j ∈ [t.a,t.b,t.c] → B i j →
      Pair t.a t.b i j ∨ Pair t.b t.c i j ∨ Pair t.a t.c i j := by
    intro i j h e
    have ne : i ≠ j := by rintro rfl; exact o.2.1.1 _ e
    simp at h; unfold Pair; grind
  have dense := denseThree o many t.p.lu t.a t.b t.b t.c t.a t.c
    (fun i j f => tri i j (sub _ _ f) ((o.2.2.2 _ _).mp f).2)
    (fun i j mi mj e => tri i j (t.inside _ _ mi mj e) e)
  have s : SShape R 6 3 := ⟨t.p,t.one,dense⟩
  obtain ⟨le,eq⟩ := upperSupport o s (by decide) (by decide) ext
  exact ⟨.inl wide,le,eq,fun _ => .inl wide⟩

def SixShape (R B : Graph V) := Nonempty (Large R B 6 3) ∨ Nonempty (Triple R B)

def SixPartition (F : Graph V) :=
  ∀ R B, Safe F R B 6 6 → SixShape R B ∨ SixShape B R

def OrdinarySix (V : Type) :=
  ∀ d, Attains (fun _ _ : V => False) 6 6 d → d ≤ 5

theorem resolveWild {F : Graph V} {n s d : Nat} (att : Attains F n s d) :
    Attains (fun _ _ : V => False) n s d := by
  obtain ⟨R,B,r,b,sr,sb,cover,_,nd,len,hr,hb⟩ := att
  let G : Graph V := fun i j => R i j ∧ ¬B i j
  refine ⟨G,B,r,b,⟨fun i h => sr.1 _ h.1,fun i j h =>
    ⟨sr.2 _ _ h.1,fun e => h.2 (sb.2 _ _ e)⟩⟩,sb,?_,?_,nd,len,?_,hb⟩
  · intro i j ne
    by_cases e : B i j
    · exact .inr e
    exact .inl ⟨(cover i j ne).resolve_right e,e⟩
  · intro i j; exact ⟨False.elim,fun h => h.1.2 h.2⟩
  rintro ⟨c⟩
  apply hr
  apply liftCycle c
  intro x y
  cases x <;> cases y <;> simp [adjoin,G] <;> grind

theorem sixBound (H : Host V) (order : H.all.length = 7) {F : Graph V}
    (part : ¬Single F → SixPartition F) (ordinary : Single F → OrdinarySix V) {d : Nat}
    (att : Attains F 6 6 d) : Bound F 6 3 d := by
  by_cases h : Single F
  · have ord := ordinary h
    obtain ⟨a,b,w⟩ := h
    let l := (H.all.erase a).erase b
    have nd : l.Nodup := (H.nd.erase _).erase _
    have len : 5 ≤ l.length := by
      unfold l
      by_cases e : b ∈ H.all.erase a
      · rw [List.length_erase_of_mem e,List.length_erase_of_mem (H.full a),order]; decide
      rw [List.erase_of_not_mem e,List.length_erase_of_mem (H.full a),order]
      decide
    have iso : ∀ i, i ∈ l → ∀ j, ¬F i j := by
      intro i mi j f
      have u := w i j f
      simp only [l,(H.nd.erase a).mem_erase_iff,H.nd.mem_erase_iff] at mi
      unfold Pair at u; grind
    have wide : Wide F 5 := by
      let g := fun i => if i ∈ l then i else a
      refine ⟨g,l,?_,nd,?_,len⟩
      · intro i j f
        obtain ⟨R,B,r,b',sr,sb,_,ex,_⟩ := att
        obtain ⟨r',b''⟩ := (ex i j).mp f
        have t := (ex j i).mpr ⟨sr.2 _ _ r',sb.2 _ _ b''⟩
        simp [g,show i ∉ l from fun m => iso i m j f,show j ∉ l from fun m => iso j m i t]
      intro i mi j mj eq
      simpa [g,mi,mj] using eq
    exact ⟨.inl wide,ord d (resolveWild att),fun _ => ⟨l,nd,len,iso⟩,fun _ => .inl wide⟩
  have aux : ∀ R B r b, Old F R B → SixShape R B → Extension R B 6 3 r b →
      Bound F 6 3 (r ++ b).length := by
    rintro R B r b o (⟨l⟩|⟨t⟩) ext
    · obtain ⟨l⟩ := l; obtain ⟨s⟩ := sixLarge o h l
      exact regBound o s (by decide) (by decide) ext
    obtain ⟨t⟩ := t; exact tripleBound H order o h t ext
  obtain ⟨z,_,_⟩ := fresh (bans := []) H.nd (by simp [order])
  obtain ⟨R,B,r,b,sr,sb,co,ex,nd,rfl,hr,hb⟩ := att
  have o : Old F R B := ⟨sr,sb,co,ex⟩
  have ext : Extension R B 6 3 r b := ⟨nd,hr,hb⟩
  rcases part h R B (forgetStar z o ext) with s|s
  · exact aux R B r b o s ext
  obtain ⟨nr,nb,dis⟩ := List.pairwise_append.mp nd
  have flip : Extension B R 6 3 b r :=
    ⟨List.pairwise_append.mpr ⟨nb,nr,fun i hi j hj => Ne.symm (dis j hj i hi)⟩,hb,hr⟩
  have bd := aux B R b r ⟨sb,sr,fun i j ne => (co i j ne).symm,
    fun i j => (ex i j).trans and_comm⟩ s flip
  rwa [List.length_append,Nat.add_comm,←List.length_append] at bd
end A5

/-! ## Main -/
namespace A5
variable {V : Type} [DecidableEq V]

/-- Precisely the outstanding structural and ordinary-colouring inputs.
    These are hypotheses, not extra axiom declarations. -/
def Inputs (F : Graph V) (n k : Nat) :=
  (7 ≤ n → PartitionTheorem F n k) ∧
  (n = 6 → ¬Single F → SixPartition F) ∧
  (n = 6 → Single F → OrdinarySix V)

/-- Conditional form of the prescribed star theorem for all n ≥ 2k ≥ 6. -/
theorem mainConditional (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (input : Inputs F n k) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) := by
  by_cases big : 7 ≤ n
  · exact prescribedStar H sf hk hn big order (input.1 big)
  have en : n = 6 := by omega
  have ek : k = 3 := by omega
  subst n k
  have res := rankFromBounds H sf hk hn order
    (fun _ h => sixBound H order (input.2.1 rfl) (input.2.2 rfl) h)
  exact ⟨fun h => False.elim (by omega),fun _ => ⟨res.1,
    fun h => False.elim (by omega),fun _ => res.2⟩⟩

end A5

-- Additional dependency reports for the extension.
#print axioms A5.successor
#print axioms A5.propagate
#print axioms A5.closeChain
#print axioms A5.closeStar
#print axioms A5.fresh
#print axioms A5.cliqueChain
#print axioms A5.insertChain
#print axioms A5.faultHead
#print axioms A5.badMem
#print axioms A5.densePath
#print axioms A5.interiors
#print axioms A5.denseForbidden
#print axioms A5.chainAdd
#print axioms A5.weave
#print axioms A5.gapTwo
#print axioms A5.anchors
#print axioms A5.crossForbidden
#print axioms A5.tSingle
#print axioms A5.tRed
#print axioms A5.tPairs
#print axioms A5.crossOfOne
#print axioms A5.sPairs
#print axioms A5.singleSplit
#print axioms A5.balancedClassification
#print axioms A5.finishGaps
#print axioms A5.fromInside
#print axioms A5.blueIncident
#print axioms A5.blueSeparate
#print axioms A5.shorter
#print axioms A5.redDetour
#print axioms A5.blockedEdge
#print axioms A5.seats
#print axioms A5.blockedCross
#print axioms A5.upperSupport
#print axioms A5.middleStar
#print axioms A5.uniqueRoot
#print axioms A5.middleNecessary
#print axioms A5.regularRank
#print axioms A5.outside
#print axioms A5.blockCount
#print axioms A5.unchanged
#print axioms A5.swapDrop
#print axioms A5.tightTwo
#print axioms A5.toTests
#print axioms A5.splitWith
#print axioms A5.fromTests
#print axioms A5.testsIff
#print axioms A5.forgetStar
#print axioms A5.zeroStar
#print axioms A5.feasibleIffStar
#print axioms A5.regBound
#print axioms A5.boundOfStructure
#print axioms A5.balancedResult
#print axioms A5.rankFromBounds
#print axioms A5.rankResult
#print axioms A5.Walk.concat
#print axioms A5.Walk.flip
#print axioms A5.Walk.same
#print axioms A5.labels
#print axioms A5.connectedIff
#print axioms A5.wideIff
#print axioms A5.simpleDrop
#print axioms A5.bridgeIff
#print axioms A5.labelsOfI
#print axioms A5.closedOfSlots
#print axioms A5.regularOfDense
#print axioms A5.regularOfLarge
#print axioms A5.classificationOfPartition
#print axioms A5.prescribedStar
#print axioms A5.pairEdge
#print axioms A5.denseThree
#print axioms A5.twoList
#print axioms A5.sixLarge
#print axioms A5.tripleBound
#print axioms A5.resolveWild
#print axioms A5.sixBound
#print axioms A5.mainConditional

-- Expand the hypotheses and final statement for review.
#print A5.Inputs
#print A5.PartitionTheorem
#print A5.SixPartition
#print A5.OrdinarySix
#print A5.Tiers
#print A5.TestA
#print A5.TestB
#check A5.mainConditional

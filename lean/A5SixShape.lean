import A5Raw
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V]

theorem twoCover {l : List V} (len : l.length = 2) {x y : V}
    (hx : x ∈ l) (hy : y ∈ l) (xy : x ≠ y) (i : V) (mi : i ∈ l) : i=x ∨ i=y := by
  apply Classical.byContradiction
  intro h
  have nd : [x,y,i].Nodup := by simp; grind
  have le := size_le nd (w := l) (by intro j mj; simp at mj; grind)
  simp [len] at le

/-- A blue 3-path inside U cannot leave a spare common outside neighbour
when m=2. This is the small case not covered by greedy completion. -/
theorem noSpare {B : Graph V} (p : Split V 5 2) (sg : Simple B)
    (cr : Cross B p.u p.x) (all : ∀ a, a ∈ p.u → Access B p.x a)
    (safe : ¬Nonempty (Cycle B 6)) {a b c t : V}
    (ma : a ∈ p.u) (mb : b ∈ p.u) (mc : c ∈ p.u) (mt : t ∈ p.u)
    (nd : [a,b,c,t].Nodup) (ab : B a b) (bc : B b c) :
    ¬ (∀ x, x ∈ p.x → B x t) := by
  intro common
  have ac : a ≠ c := by simp [List.nodup_cons] at nd; grind
  obtain ⟨x,y,hx,hy,xy,xa,yc⟩ := anchors cr p.nx (by rw [p.lx]; decide) ma mc ac (all a ma) (all c mc)
  have xu := (p.mem x).mp hx
  have yu := (p.mem y).mp hy
  have nn : [x,a,b,c,y,t].Nodup := by simp [List.nodup_cons] at nd ⊢; grind
  exact safe (closeChain nn rfl (by decide) ⟨xa,ab,bc,sg.2 _ _ yc,common y hy,sg.2 _ _ (common x hx)⟩)

theorem sixTripleFromPath {F R B : Graph V} (l : RawLarge R 6 3) (safe : Safe F R B 6 6)
    (all : ∀ a, a ∈ l.p.u → Access B l.p.x a) {a b c : V} (nd : [a,b,c].Nodup)
    (su : [a,b,c] ⊆ l.p.u) (ab : B a b) (bc : B b c) : Nonempty (Triple R B) := by
  let p := l.p
  have o : Old F R B := ⟨safe.1,safe.2.1,safe.2.2.1,safe.2.2.2.1⟩
  have blue := safe.2.2.2.2.2
  have red := safe.2.2.2.2.1
  have sg := o.2.1
  have cr := rawCross o l
  have au : a ∈ p.u ∧ b ∈ p.u ∧ c ∈ p.u := ⟨su (by simp),su (by simp),su (by simp)⟩
  obtain ⟨d,md,df⟩ := fresh (bans := [a,b,c]) p.nu (by simp [p.lu])
  obtain ⟨e,me,ef⟩ := fresh (bans := [a,b,c,d]) p.nu (by simp [p.lu])
  have dis := fun i => (p.mem i).mp
  have miss (t : V) (mt : t ∈ p.u) (nt : t ∉ [a,b,c]) : ∃ w, w ∈ p.x ∧ ¬B w t := by
    apply Classical.byContradiction
    intro no
    have ng : [a,b,c,t].Nodup := by simp [List.nodup_cons] at nd nt ⊢; grind
    apply noSpare p sg cr all blue au.1 au.2.1 au.2.2 mt ng ab bc
    intro w mw; exact Classical.byContradiction (fun no' => no ⟨w,mw,no'⟩)
  obtain ⟨u,mu,ud⟩ := miss d md df
  have ec : e ∉ [a,b,c] := by simp at ef ⊢; grind
  obtain ⟨v,mv,ve⟩ := miss e me ec
  have de : d ≠ e := by simp at ef; grind
  have uv : u ≠ v := by rintro rfl; exact (cr u mu d e md me de).elim ud ve
  have ends := twoCover p.lx mu mv uv
  have missU (w : V) (mw : w ∈ p.x) : ∃ t, t ∈ p.u ∧ ¬B w t := by
    rcases ends w mw with rfl|rfl
    · exact ⟨d,md,ud⟩
    · exact ⟨e,me,ve⟩
  have common (t : V) (mt : t ∈ [a,b,c]) : ∀ w, w ∈ p.x → B w t := by
    intro w mw; rcases ends w mw with rfl|rfl
    · exact (cr w mu d t md (su mt) (by rintro rfl; exact df mt)).resolve_left ud
    · exact (cr w mv e t me (su mt) (by rintro rfl; exact ec mt)).resolve_left ve
  have inside (i j : V) (mi : i ∈ p.u) (mj : j ∈ p.u) (f : B i j) : i ∈ [a,b,c] ∧ j ∈ [a,b,c] := by
    have single (i j : V) (mi : i ∈ p.u) (mj : j ∈ p.u) (f : B i j) : i ∈ [a,b,c] := by
      apply Classical.byContradiction
      intro out
      have ij : i ≠ j := by rintro rfl; exact sg.1 _ f
      have collide (r s : V) (mr : r ∈ p.u) (ms : s ∈ p.u) (rs : B r s)
          (ri : r ≠ i) (si : s ≠ i) : j=r ∨ j=s := by
        apply Classical.byContradiction
        intro no
        have neq : r ≠ s := by rintro rfl; exact sg.1 _ rs
        have nn : [i,j,r,s].Nodup := by simp [List.nodup_cons]; grind
        exact blue (accessibleFourTwo p sg cr all nn (by intro t ht; simp at ht; grind) f rs)
      have ca := collide a b au.1 au.2.1 ab (by simp at out; grind) (by simp at out; grind)
      have cb := collide b c au.2.1 au.2.2 bc (by simp at out; grind) (by simp at out; grind)
      have jb : j=b := by simp [List.nodup_cons] at nd; grind
      subst j
      have nn : [i,b,a,c].Nodup := by simp [List.nodup_cons] at nd out ⊢; grind
      exact noSpare p sg cr all blue mi au.2.1 au.1 au.2.2 nn f (sg.2 _ _ ab) (common c (by simp))
    exact ⟨single i j mi mj f,single j i mj mi (sg.2 _ _ f)⟩
  refine ⟨⟨p,l.one,missU,a,b,c,nd,inside,?_⟩⟩
  intro w t mw mt wt i j mi mj rij
  have ne : w ≠ t := by rintro rfl; exact o.1.1 _ wt
  have ij : i ≠ j := by rintro rfl; exact o.1.1 _ rij
  have ru : R u d := (o.2.2.1 _ _ (by rintro rfl; exact dis _ mu md)).resolve_right ud
  have rv : R v e := (o.2.2.1 _ _ (by rintro rfl; exact dis _ mv me)).resolve_right ve
  have di : R d i := (o.2.2.1 _ _ (by rintro rfl; exact df mi)).resolve_right
    (fun h => df (inside d i md (su mi) h).1)
  have je : R j e := (o.2.2.1 _ _ (by rintro rfl; exact ec mj)).resolve_right
    (fun h => ec (inside j e (su mj) me h).2)
  have hw := ends w mw
  have ht := ends t mt
  have vu : R v u := by rcases hw with rfl|rfl <;> rcases ht with h|h <;> subst t <;> first | contradiction | exact wt | exact o.1.2 _ _ wt
  have uu := dis _ mu
  have vv := dis _ mv
  have im : i ∈ p.u := su mi
  have jm : j ∈ p.u := su mj
  have n : ∀ (r s : V) (L : List V), r ∉ L → s ∈ L → r ≠ s := fun _ _ _ a b eq => a (eq ▸ b)
  have nn : [u,d,i,j,e,v].Nodup := by
    simp [List.nodup_cons,uv,n u d _ uu md,n u i _ uu im,n u j _ uu jm,n u e _ uu me,
      n d i _ df mi,n d j _ df mj,de,Ne.symm (n v d _ vv md),ij,
      Ne.symm (n e i _ ec mi),Ne.symm (n v i _ vv im),
      Ne.symm (n e j _ ec mj),Ne.symm (n v j _ vv jm),Ne.symm (n v e _ vv me)]
  exact red (closeChain nn rfl (by decide) ⟨ru,di,rij,je,o.1.2 _ _ rv,vu⟩)
end A5

import A5Accessible
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V]

/-- A middle outside vertex can be removed without destroying accessibility:
if a vertex has a sole outside neighbour, every *other* outside vertex sees
every other vertex of U. -/
theorem removableMiddle {G : Graph V} {u X : List V} (nd : X.Nodup) (len : 3 ≤ X.length)
    (cr : Cross G u X) (all : ∀ a, a ∈ u → Access G X a) :
    ∃ t, t ∈ X ∧ ∀ a, a ∈ u → Access G (X.erase t) a := by
  by_cases ex : ∃ a, a ∈ u ∧ ∃ x, x ∈ X ∧ G x a ∧ ∀ y, y ∈ X → G y a → y = x
  · obtain ⟨a,ma,x,mx,xa,only⟩ := ex
    obtain ⟨t,mt,tx⟩ := fresh (bans := [x]) nd (by simp; omega)
    obtain ⟨y,my,both⟩ := fresh (bans := [x,t]) nd (by simp; omega)
    simp at tx both
    refine ⟨t,mt,?_⟩
    intro b mb
    by_cases eq : a = b
    · subst b; exact ⟨x,nd.mem_erase_iff.mpr ⟨Ne.symm tx,mx⟩,xa⟩
    exact ⟨y,nd.mem_erase_iff.mpr ⟨both.2,my⟩,
      (cr y my a b ma mb eq).resolve_left (fun h => both.1 (only y my h))⟩
  obtain ⟨t,mt,_⟩ := fresh (bans := []) nd (by simp; omega)
  refine ⟨t,mt,?_⟩
  intro b mb
  apply Classical.byContradiction
  intro no
  obtain ⟨y,my,yb⟩ := all b mb
  have forced (v : V) (mv : v ∈ X) (vb : G v b) : v = t :=
    Classical.byContradiction (fun ne => no ⟨v,nd.mem_erase_iff.mpr ⟨ne,mv⟩,vb⟩)
  exact ex ⟨b,mb,y,my,yb,fun v mv vb => (forced v mv vb).trans (forced y my yb).symm⟩

private theorem orientedTail {G : Graph V} {q m : Nat} (p : Split V q m)
    (sg : Simple G) (cr : Cross G p.u p.x) (room : m+4 ≤ q)
    {x t y a b c d : V} (outs : [x,t,y].Nodup) (sx : [x,t,y] ⊆ p.x)
    (ins : [a,b,c,d].Nodup) (su : [a,b,c,d] ⊆ p.u)
    (xa : G x a) (ab : G a b) (bt : G b t) (tc : G t c) (cd : G c d) (dy : G d y) :
    Nonempty (Cycle G (2*m+2)) := by
  have mt : t ∈ p.x := sx (by simp)
  have hx : x ∈ p.x := sx (by simp)
  have hy : y ∈ p.x := sx (by simp)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at outs
  have nd := p.nx.erase t
  have lx := List.length_erase_of_mem mt
  obtain ⟨xs,ns,ls,sub⟩ := interiors nd (a := y) (b := x)
    (p.nx.mem_erase_iff.mpr ⟨by grind,hy⟩) (p.nx.mem_erase_iff.mpr ⟨by grind,hx⟩) (by grind)
  have sub' : y::x::xs ⊆ p.x := fun _ h => List.mem_of_mem_erase (sub h)
  have lm := p.lx
  obtain ⟨w,hw,nw,lw,mem⟩ := weave (gapTwo sg cr) p.nu (fun i => (p.mem i).mp) ns sub' [a,b,c,d]
    (by simp [p.lu]; omega)
  have xu := (p.mem x).mp hx
  have yu := (p.mem y).mp hy
  have tu := (p.mem t).mp mt
  have au : a ∈ p.u ∧ b ∈ p.u ∧ c ∈ p.u ∧ d ∈ p.u := ⟨su (by simp),su (by simp),su (by simp),su (by simp)⟩
  have avoid : ∀ i, i ∈ w → i ≠ x ∧ i ≠ t ∧ i ≠ y ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
    intro i hi; rcases mem i hi with h|⟨h,z⟩
    · have mi := p.nx.mem_erase_iff.mp (sub (by simp [h] : i ∈ y::x::xs))
      have := (p.mem i).mp mi.2
      simp [List.nodup_cons] at ns; grind
    · simp at z; grind
  have nn : (x::a::b::t::c::d::y::w).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at ins ⊢; repeat' constructor <;> grind
  exact closeChain nn (by simp; omega) (by omega) ⟨xa,ab,bt,tc,cd,dy,hw⟩

omit [DecidableEq V] in
private theorem orient {G : Graph V} {a b t : V} {u X : List V} (sg : Simple G)
    (cr : Cross G u X) (ma : a ∈ u) (mb : b ∈ u) (mt : t ∈ X) (e : G a b) :
    ∃ i j, Pair a b i j ∧ G i j ∧ G t j := by
  have ne : a ≠ b := by rintro rfl; exact sg.1 _ e
  rcases cr t mt a b ma mb ne with h|h
  · exact ⟨b,a,.inr ⟨rfl,rfl⟩,sg.2 _ _ e,h⟩
  · exact ⟨a,b,.inl ⟨rfl,rfl⟩,e,h⟩

theorem accessibleFourMany {G : Graph V} {q m : Nat} (p : Split V q m)
    (sg : Simple G) (cr : Cross G p.u p.x) (big : 3 ≤ m) (room : m+4 ≤ q)
    (all : ∀ a, a ∈ p.u → Access G p.x a)
    {a b c d : V} (nd : [a,b,c,d].Nodup) (su : [a,b,c,d] ⊆ p.u)
    (ab : G a b) (cd : G c d) : Nonempty (Cycle G (2*m+2)) := by
  obtain ⟨t,mt,rest⟩ := removableMiddle p.nx (by rw [p.lx]; omega) cr all
  obtain ⟨i,j,pij,ij,tj⟩ := orient sg cr (su (by simp)) (su (by simp)) mt ab
  obtain ⟨v,u,pvu,vu,tu⟩ := orient sg cr (su (by simp)) (su (by simp)) mt cd
  have au : a ∈ p.u ∧ b ∈ p.u ∧ c ∈ p.u ∧ d ∈ p.u := ⟨su (by simp),su (by simp),su (by simp),su (by simp)⟩
  unfold Pair at pij pvu
  have ins : [i,j,u,v].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd ⊢; grind
  have su' : [i,j,u,v] ⊆ p.u := by intro o m; simp at m; grind
  have iv : i ≠ v := by simp [List.nodup_cons] at ins; grind
  have cr' : Cross G p.u (p.x.erase t) := fun x hx => cr x (List.mem_of_mem_erase hx)
  obtain ⟨x,y,mx,my,xy,xi,yv⟩ := anchors cr' (p.nx.erase _)
    (by have := List.length_erase_of_mem mt; have := p.lx; omega)
    (su' (by simp)) (su' (by simp)) iv (rest _ (su' (by simp))) (rest _ (su' (by simp)))
  obtain ⟨xt,hx⟩ := p.nx.mem_erase_iff.mp mx
  obtain ⟨yt,hy⟩ := p.nx.mem_erase_iff.mp my
  exact orientedTail p sg cr room (x := x) (t := t) (y := y) (by simp; grind)
    (by intro o m; simp at m; grind) ins su' xi ij (sg.2 _ _ tj) tu (sg.2 _ _ vu) (sg.2 _ _ yv)

theorem accessibleFourTwo {G : Graph V} {q : Nat} (p : Split V q 2)
    (sg : Simple G) (cr : Cross G p.u p.x) (all : ∀ a, a ∈ p.u → Access G p.x a)
    {a b c d : V} (nd : [a,b,c,d].Nodup) (su : [a,b,c,d] ⊆ p.u)
    (ab : G a b) (cd : G c d) : Nonempty (Cycle G 6) := by
  have au : a ∈ p.u ∧ b ∈ p.u ∧ c ∈ p.u ∧ d ∈ p.u := ⟨su (by simp),su (by simp),su (by simp),su (by simp)⟩
  have ab' : a ≠ b := by rintro rfl; exact sg.1 _ ab
  have cd' : c ≠ d := by rintro rfl; exact sg.1 _ cd
  obtain ⟨x,y,hx,hy,xy,xa,yb⟩ := anchors cr p.nx (by rw [p.lx]; decide) au.1 au.2.1 ab' (all a au.1) (all b au.2.1)
  obtain ⟨t,v,ht,hv,tv,tc,vd⟩ := anchors cr p.nx (by rw [p.lx]; decide) au.2.2.1 au.2.2.2 cd' (all c au.2.2.1) (all d au.2.2.2)
  have cover (o : V) (mo : o ∈ p.x) : o = x ∨ o = y := by
    apply Classical.byContradiction
    intro h
    have nn : [x,y,o].Nodup := by simp; grind
    have hh := size_le nn (w := p.x) (by intro z mz; simp at mz; grind)
    simp [p.lx] at hh
  have xu := (p.mem x).mp hx
  have yu := (p.mem y).mp hy
  have xt := cover t ht
  have xv := cover v hv
  have up : (G y c ∧ G d x) ∨ (G y d ∧ G c x) := by
    have dc := sg.2 _ _ vd
    have cc := sg.2 _ _ tc
    grind
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
  rcases up with ⟨yc,dx⟩|⟨yd,cx⟩
  · have nn : [x,a,b,y,c,d].Nodup := by simp [List.nodup_cons]; grind
    exact closeChain nn rfl (by decide) ⟨xa,ab,sg.2 _ _ yb,yc,cd,dx⟩
  · have nn : [x,a,b,y,d,c].Nodup := by simp [List.nodup_cons]; grind
    exact closeChain nn rfl (by decide) ⟨xa,ab,sg.2 _ _ yb,yd,sg.2 _ _ cd,cx⟩
end A5

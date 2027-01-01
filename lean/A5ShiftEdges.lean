import A5ShiftTriangle
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V]
private theorem shiftedTail {G : Graph V} {q m : Nat} (p : Split V q m)
    {D : Nat} (gap : Gaps G p.u p.x D) (room : m+2+D ≤ q)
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
  obtain ⟨w,hw,nw,lw,mem⟩ := weave gap p.nu (fun i => (p.mem i).mp) ns sub' [a,b,c,d]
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
private theorem orientPair {G : Graph V} (sg : Simple G) {a b x : V} (ab : G a b) (h : G x a ∨ G x b) :
    ∃ i j, Pair a b i j ∧ G x i ∧ G i j := by
  rcases h with h|h
  · exact ⟨a,b,.inl ⟨rfl,rfl⟩,h,ab⟩
  exact ⟨b,a,.inr ⟨rfl,rfl⟩,h,sg.2 _ _ ab⟩

/-- Two disjoint shifted edges with a common exterior centre that sees
all four endpoints can be inserted into a blue alternating cycle. -/
theorem bridgeTwoEdges {G : Graph V} {q m D : Nat} (p : Split V q m) (sg : Simple G)
    (gap : Gaps G p.u p.x D) (min : 2≤m) (room : 3≤m → m+2+D≤q)
    {t a b c d : V} (mt : t∈p.x) (ns : [a,b,c,d].Nodup) (su : [a,b,c,d]⊆p.u)
    (ab : G a b) (cd : G c d) (tc : ∀ i, i∈[a,b,c,d] → G t i)
    (others : ∀ x, x∈p.x → x≠t → (G x a ∨ G x b) ∧ (G x c ∨ G x d)) :
    Nonempty (Cycle G (2*m+2)) := by
  obtain ⟨x,mx,xt⟩ := fresh (bans := [t]) p.nx (by rw [p.lx]; simp; omega)
  have dif : x≠t := by simpa using xt
  obtain ⟨i,j,pij,xi,ij⟩ := orientPair sg ab (others x mx dif).1
  have branch (y : V) (my : y∈p.x) (yt : y≠t) (flag : x=y ∧ m=2 ∨ x≠y) : Nonempty (Cycle G (2*m+2)) := by
    obtain ⟨v,w,pvw,yv,vw⟩ := orientPair sg cd (others y my yt).2
    have aU := su (show a∈[a,b,c,d] by simp); have bU := su (show b∈[a,b,c,d] by simp)
    have cU := su (show c∈[a,b,c,d] by simp); have dU := su (show d∈[a,b,c,d] by simp)
    have memT (i : V) (h : i=a ∨ i=b ∨ i=c ∨ i=d) := tc i (by simpa using h)
    unfold Pair at pij pvw
    have nn : [i,j,w,v].Nodup := by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at ns ⊢; grind
    have inc : [i,j,w,v] ⊆ p.u := by intro l ml; simp at ml; grind
    have tj : G t j := memT _ (by grind)
    have tw : G t w := memT _ (by grind)
    rcases flag with ⟨rfl,m2⟩|xy
    · have xo := (p.mem x).mp mx; have toff := (p.mem t).mp mt
      have facts : i∈p.u ∧ j∈p.u ∧ w∈p.u ∧ v∈p.u := ⟨inc (by simp),inc (by simp),inc (by simp),inc (by simp)⟩
      have all : [x,i,j,t,w,v].Nodup := by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nn ⊢; grind
      exact closeChain all (by simp; omega) (by omega) ⟨xi,ij,sg.2 _ _ tj,tw,sg.2 _ _ vw,sg.2 _ _ yv⟩
    have three : 3≤m := by
      have nn : [x,t,y].Nodup := by simp [dif,xy,Ne.symm yt]
      have ss := size_le nn (w := p.x) (by intro i mi; simp at mi; grind)
      simp [p.lx] at ss; exact ss
    exact shiftedTail p gap (room three) (x := x) (t := t) (y := y) (by simp [dif,xy,Ne.symm yt])
      (by intro l ml; simp at ml; grind) nn inc xi ij (sg.2 _ _ tj) tw (sg.2 _ _ vw) (sg.2 _ _ yv)
  by_cases eq : m=2
  · exact branch x mx dif (.inl ⟨rfl,eq⟩)
  obtain ⟨y,my,ne⟩ := fresh (bans := [x,t]) p.nx (by rw [p.lx]; simp; omega)
  simp at ne
  exact branch y my ne.2 (.inr (Ne.symm ne.1))
#print axioms bridgeTwoEdges
end A5



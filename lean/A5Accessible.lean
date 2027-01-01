import A5Blocked
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1200000
variable {V : Type} [DecidableEq V]

/-- When all ends can be reached from X, any two-edge blue path in U
forces the forbidden cycle as soon as q ≥ m+4. -/
theorem accessibleThree {G : Graph V} {q m : Nat} (p : Split V q m)
    (sg : Simple G) (cr : Cross G p.u p.x) (big : 2 ≤ m) (room : m+4 ≤ q)
    {a b c : V} (ma : a ∈ p.u) (mb : b ∈ p.u) (mc : c ∈ p.u) (ac : a ≠ c)
    (aa : Access G p.x a) (cc : Access G p.x c) (e : G a b) (f : G b c) :
    Nonempty (Cycle G (2*m+2)) := by
  obtain ⟨x,y,hx,hy,xy,xa,yc⟩ := anchors cr p.nx (by rw [p.lx]; omega) ma mc ac aa cc
  obtain ⟨xs,ns,lx,sub⟩ := interiors p.nx hy hx (Ne.symm xy)
  have l := p.lx
  have dis := fun i => (p.mem i).mp
  obtain ⟨w,hw,nw,lw,mem⟩ := weave (gapTwo sg cr) p.nu dis ns sub [a,b,c]
    (by simp [p.lu]; omega)
  have xu := dis _ hx
  have yu := dis _ hy
  have xy' : x ∉ xs ∧ y ∉ xs := by simp [List.nodup_cons] at ns; grind
  have avoid : ∀ i, i ∈ w → i ≠ x ∧ i ≠ y ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c := by
    intro i hi; rcases mem i hi with h|⟨h,t⟩
    · have sx : i ∈ p.x := sub (by simp [h])
      have := dis _ sx; grind
    · simp at t; grind
  have ab : a ≠ b := by rintro rfl; exact sg.1 _ e
  have bc : b ≠ c := by rintro rfl; exact sg.1 _ f
  have nn : (x::a::b::c::y::w).Nodup := by simp only [List.nodup_cons,List.mem_cons]; grind
  exact closeChain nn (by simp; omega) (by omega) ⟨xa,e,f,sg.2 _ _ yc,hw⟩

/-- All-accessible safe partitions have matching blue graph inside U,
except in the small diagonal regime where the room hypothesis fails. -/
theorem accessibleMatching {G : Graph V} {q m : Nat} (p : Split V q m)
    (sg : Simple G) (cr : Cross G p.u p.x) (big : 2 ≤ m) (room : m+4 ≤ q)
    (all : ∀ a, a ∈ p.u → Access G p.x a) (safe : ¬Nonempty (Cycle G (2*m+2))) :
    ∀ a b c, a ∈ p.u → b ∈ p.u → c ∈ p.u → G a b → G b c → a=c := by
  intro a b c ma mb mc e f
  apply Classical.byContradiction
  intro ac
  exact safe (accessibleThree p sg cr big room ma mb mc ac (all a ma) (all c mc) e f)

#print axioms accessibleMatching
end A5

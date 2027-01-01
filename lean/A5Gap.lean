import A5SwitchCount
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V]
theorem weaveTrack {G : Graph V} {u X : List V} {D : Nat}
    (gap : Gaps G u X D) (nd : u.Nodup) (dis : ∀ x, x ∈ X → x ∉ u)
    {x y : V} {xs : List V} (nx : (x::y::xs).Nodup) (sub : (x::y::xs) ⊆ X)
    (ban : List V) (room : xs.length + 1 + ban.length + D ≤ u.length) :
    ∃ w, Chain G x w y ∧ w.Nodup ∧ w.length = 2*xs.length+1 ∧
      (∀ i, i ∈ w → i ∈ xs ∨ (i ∈ u ∧ i ∉ ban)) ∧
      ∃ slots : List V, slots.length = xs.length+1 ∧ ∀ i, i ∈ w → i ∈ xs ∨ i ∈ slots := by
  induction xs generalizing x ban with
  | nil =>
    obtain ⟨bad,le,e⟩ := gap x y (sub (by simp)) (sub (by simp)) (by simpa using nx)
    obtain ⟨i,mi,ni⟩ := fresh (bans := ban ++ bad) nd (by rw [List.length_append]; omega)
    simp only [List.mem_append,not_or] at ni
    exact ⟨[i],e i mi ni.2,by simp,rfl,by simpa using And.intro mi ni.1,[i],rfl,by simp⟩
  | cons t ts ih =>
    simp only [List.nodup_cons,List.mem_cons] at nx
    obtain ⟨bad,le,e⟩ := gap x t (sub (by simp)) (sub (by simp)) (by grind)
    obtain ⟨i,mi,ni⟩ := fresh (bans := ban ++ bad) nd (by rw [List.length_append]; omega)
    simp only [List.mem_append,not_or] at ni
    have mt := sub (show t ∈ x::y::t::ts by simp)
    have nt := dis _ mt
    have st : (t::y::ts) ⊆ X := by
      intro j hj; apply sub; simp only [List.mem_cons] at *; grind
    obtain ⟨w,hw,nw,lw,sw,slots,ns,ss⟩ := ih (x := t)
      (by simp only [List.nodup_cons,List.mem_cons]; grind) st (i::ban)
      (by simp at room ⊢; omega)
    have ti : t ≠ i := by rintro rfl; contradiction
    have it : i ∉ ts := fun h => dis i (st (by simp [h])) mi
    obtain ⟨xi,it'⟩ := e i mi ni.2
    refine ⟨i::t::w,⟨xi,it',hw⟩,?_,by simp; omega,?_,i::slots,by simp [ns],?_⟩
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
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · exact .inr ⟨mi,ni.1⟩
      rcases List.mem_cons.mp h with rfl|h
      · exact .inl (by simp)
      rcases sw j h with a|⟨m,n⟩
      · exact .inl (by simp [a])
      exact .inr ⟨m,fun z => n (List.mem_cons_of_mem _ z)⟩

    · intro j hj
      rcases List.mem_cons.mp hj with rfl|h; exact .inr (by simp)
      rcases List.mem_cons.mp h with rfl|h; exact .inl (by simp)
      exact (ss j h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- Reserve the gap xy first and yz last. Different gap lists compensate
for the borderline loss of one available interior point. -/
theorem closeThreeGaps {G : Graph V} {u X : List V} {D : Nat}
    (gap : Gaps G u X D) (nd : u.Nodup) (dis : ∀ a, a∈X → a∉u)
    {x y z r : V} {xs : List V} (nx : (x::y::z::xs).Nodup) (sub : (x::y::z::xs)⊆X)
    (room : xs.length+2+D≤u.length) (mr : r∈u) (xr : G x r) (ry : G r y)
    (p : V → Bool) (last : ∀ i, i∈u → p i=true → G y i ∧ G i z)
    (lastRoom : xs.length+2+(if p r then 1 else 0)≤(u.filter p).length) :
    Nonempty (Cycle G (2*(xs.length+3))) := by
  have nz : (z::x::xs).Nodup := by simp only [List.nodup_cons,List.mem_cons] at nx ⊢; grind
  have sm : (z::x::xs)⊆X := by intro a ma; apply sub; simp only [List.mem_cons] at ma ⊢; grind
  obtain ⟨w,hw,nw,lw,sw,slots,ns,ss⟩ := weaveTrack gap nd dis nz sm [r] (by simpa using room)
  let ban := if p r then r::slots else slots
  have lb : ban.length < (u.filter p).length := by
    cases h : p r <;> simp [ban,h,ns] at lastRoom ⊢ <;> omega
  obtain ⟨t,mt,nt⟩ := fresh (bans := ban) (nd.sublist List.filter_sublist) lb
  obtain ⟨tu,pt⟩ := List.mem_filter.mp mt
  obtain ⟨yt,tz⟩ := last _ tu pt
  have ts : t∉slots := by intro h; cases pr : p r <;> simp [ban,pr,h] at nt
  have tr : t≠r := by rintro rfl; simp [ban,pt] at nt
  have ox := dis x (sub (by simp)); have oy := dis y (sub (by simp)); have oz := dis z (sub (by simp))
  have rest (a : V) (ma : a∈xs) : a∉u := dis a (sub (by simp [ma]))
  have rw0 : r∉w := by intro m; rcases sw r m with h|h; exact rest r h mr; exact h.2 (by simp)
  have tw0 : t∉w := by intro m; rcases ss t m with h|h; exact rest t h tu; exact ts h
  have nod : (x::r::y::t::z::w).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or] at nx ⊢
    have old (a : V) (out : a∉u) (a0 : a∉xs) : a∉w := by
      intro m; exact (sw a m).elim a0 (fun h => out h.1)
    have xw := old x ox nx.1.2.2; have yw := old y oy nx.2.1.2; have zw := old z oz nx.2.2.1
    grind
  exact closeChain nod (by simp; omega) (by omega) ⟨xr,ry,yt,tz,hw⟩
#print axioms closeThreeGaps
end A5

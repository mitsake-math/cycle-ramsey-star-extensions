import A5TripleNeighbors
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V]
omit [DecidableEq V] in
/-- Mark the first |Y| gaps of a fixed order of W. An unmarked
gap needs its old edge; if every gap is marked no W edges are needed. -/
theorem intersperseCross {G : Graph V} (sg : Simple G) {a b : V} (l Y : List V)
    (nw : (a::b::l).Nodup) (ny : Y.Nodup)
    (dis : ∀ j,j∈Y → j∉a::b::l)
    (cross : ∀ i j,i∈a::b::l → j∈Y → G i j)
    (cap : Y.length≤l.length+1) (tr : Chain G a l b ∨ Y.length=l.length+1) :
    ∃ w, Chain G a w b ∧ (a::b::w).Nodup ∧ w.length=l.length+Y.length ∧ ∀ i,i∈w → i∈l ∨ i∈Y := by
  induction l generalizing a Y with
  | nil =>
    cases Y with
    | nil => exact ⟨[],tr.resolve_right (by simp),nw,rfl,by simp⟩
    | cons y ys =>
      have eq : ys=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons,List.length_nil] at cap;omega)
      subst ys
      have v := dis y (by simp); simp at v
      exact ⟨[y],⟨cross a y (by simp) (by simp),sg.2 _ _ (cross b y (by simp) (by simp))⟩,
        by simp at nw ⊢; grind,rfl,by simp⟩
  | cons x xs ih =>
    cases Y with
    | nil => exact ⟨x::xs,tr.resolve_right (by simp),nw,by simp,by simp⟩
    | cons y ys =>
      have by' := dis y (by simp)
      have fresh : y∉ys := (List.nodup_cons.mp ny).1
      have sub : (x::b::xs)⊆a::b::x::xs := by intro i mi; simp only [List.mem_cons] at *; grind
      obtain ⟨w,hw,nw',lw,sw⟩ := ih (a:=x) ys
        (by simp only [List.nodup_cons,List.mem_cons,not_or] at nw ⊢; grind) (List.nodup_cons.mp ny).2
        (fun i mi h => dis i (by simp [mi]) (sub h)) (fun i j mi mj => cross i j (sub mi) (by simp [mj]))
        (by simp at cap ⊢; omega) (tr.imp (fun h => h.2) (by simp))
      have yw : y∉w := fun v => (sw y v).elim (fun h => by' (by simp [h])) fresh
      have an : a∉ys := fun yy => dis a (by simp [yy]) (by simp)
      have aw : a∉w := fun v => (sw a v).elim (fun h => (List.nodup_cons.mp nw).1 (by simp [h])) an
      have n : (a::b::y::x::w).Nodup := by
        simp only [List.nodup_cons,List.mem_cons,not_or] at nw nw' by' ⊢; repeat' constructor <;> grind
      refine ⟨y::x::w,⟨cross a y (by simp) (by simp),sg.2 _ _ (cross x y (by simp) (by simp)),hw⟩,n,by simp;omega,?_⟩
      intro i mi; rcases List.mem_cons.mp mi with rfl|mi; exact .inr (by simp)
      rcases List.mem_cons.mp mi with rfl|mi; exact .inl (by simp)
      exact (sw i mi).imp (List.mem_cons_of_mem x) (List.mem_cons_of_mem y)

/-- A near-clique of order at least four has a spanning path starting
at any requested vertex, with a freely chosen other end. -/
theorem oneFaultStart {G : Graph V} {W : List V} (nd : W.Nodup) (four : 4≤W.length)
    {u v : V} (mu : u∈W) (mv : v∈W) (uv : u≠v)
    (fault : ∀ i j,i∈W → j∈W → i≠j → ¬G i j → Pair u v i j) {a : V} (ma : a∈W) :
    ∃ b l, Chain G a l b ∧ (a::b::l).Nodup ∧ l.length+2=W.length ∧ (a::b::l)⊆W := by
  have chain (s t : V) (l : List V) (n : (s::t::l).Nodup) (sub : (s::t::l)⊆W) (len : 0<l.length)
      (un : ∀ i j, Pair u v i j → Pair s t i j) : Chain G s l t := by
    apply cliqueChain n
    intro i j mi mj ne np
    apply Classical.byContradiction; intro ng
    have bad := un i j (fault i j (sub mi) (sub mj) ne ng)
    exact np.elim (fun h => h bad) (fun h => by simp [h] at len)
  by_cases au : a=u
  · subst a
    obtain ⟨l,n,le,sub⟩ := interiors nd mu mv uv
    exact ⟨v,l,chain u v l n sub (by omega) (fun _ _ => id),n,le,sub⟩
  by_cases av : a=v
  · subst a
    obtain ⟨l,n,le,sub⟩ := interiors nd mv mu (Ne.symm uv)
    exact ⟨u,l,chain v u l n sub (by omega) (by intro i j h; unfold Pair at *; grind),n,le,sub⟩
  obtain ⟨l,n,le,sub⟩ := interiors (nd.erase a)
    (nd.mem_erase_iff.mpr ⟨Ne.symm au,mu⟩) (nd.mem_erase_iff.mpr ⟨Ne.symm av,mv⟩) uv
  have sub' : (u::v::l)⊆W := fun _ m => List.mem_of_mem_erase (sub m)
  have ra := List.length_erase_of_mem ma
  have hw := chain u v l n sub' (by omega) (fun _ _ => id)
  have al : a∉l := fun m => nd.not_mem_erase (sub (by simp [m]))
  have au' : G a u := Classical.byContradiction (fun h => by have f := fault a u ma mu au h; unfold Pair at f; grind)
  exact ⟨v,u::l,⟨au',hw⟩,by simp only [List.nodup_cons,List.mem_cons,not_or] at n ⊢; grind,
    by simp; omega,by intro i mi; simp only [List.mem_cons] at mi; rcases mi with rfl|rfl|rfl|mi; exact ma; exact mv; exact mu; exact sub' (by simp [mi])⟩
#print axioms oneFaultStart
end A5

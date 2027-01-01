import A5
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1200000
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
private theorem chainPrefix {G : Graph V} {a b z : V} (l t : List V)
    (h : Chain G a (l ++ z :: t) b) : Chain G a l z := by
  induction l generalizing a with
  | nil => exact h.1
  | cons x xs ih => exact ⟨h.1, ih h.2⟩

/-- Delete loops from a finite walk in X while retaining the endpoints and ambient edges. -/
theorem inducedSimplePath {G : Graph V} {X : List V} {a b : V}
    (w : Walk (Induced G X) a b) (ma : a ∈ X) (ne : a ≠ b) :
    ∃ l, Chain G a l b ∧ (a :: l ++ [b]).Nodup ∧ (a :: l ++ [b]) ⊆ X := by
  induction w with
  | refl => exact False.elim (ne rfl)
  | @step y z w e ih =>
    obtain ⟨_,mz,edge⟩ := e
    by_cases eq : a = y
    · subst y
      exact ⟨[],edge,by simpa using ne,by intro j hj; simp at hj; grind⟩
    obtain ⟨l,h,nd,sub⟩ := ih eq
    by_cases zmem : z ∈ l
    · obtain ⟨pre,suf,hl⟩ := List.mem_iff_append.mp zmem
      subst l
      have sl : (a :: pre ++ [z]).Sublist (a :: (pre ++ z::suf) ++ [y]) := by
        apply List.Sublist.cons₂
        change (pre ++ [z]).Sublist ((pre ++ z::suf) ++ [y])
        rw [List.append_assoc]
        exact (List.singleton_sublist.mpr (List.mem_cons_self ..)).append_left _
      exact ⟨pre,chainPrefix pre suf h,nd.sublist sl,fun _ m => sub (sl.subset m)⟩
    by_cases zy : z = y
    · subst z; exact ⟨l,h,nd,sub⟩
    have em : z ∉ a :: l ++ [y] := by simp [zmem,zy,Ne.symm ne]
    refine ⟨l ++ [y],chainAdd (w := []) h edge,?_,?_⟩
    · have nn : ((a::l ++ [y]) ++ [z]).Nodup := List.pairwise_append.mpr
        ⟨nd,by simp,by intro i hi j hj; simp at hj; grind⟩
      simpa [List.append_assoc] using nn
    intro i hi
    have hi' : i ∈ (a::l ++ [y]) ++ [z] := by simpa [List.append_assoc] using hi
    rcases List.mem_append.mp hi' with g|g
    · exact sub g
    simp at g; exact g ▸ mz

/-- A clique with at most one possible missing edge has any shorter fixed-end
path with at least one internal vertex, provided at least one vertex may be omitted. -/
theorem shortOneFault {G : Graph V} {u : List V} (nd : u.Nodup) {a b c d : V}
    (ha : a ∈ u) (hb : b ∈ u) (ab : a ≠ b) {t : Nat} (pos : 1 ≤ t)
    (room : t+3 ≤ u.length)
    (miss : ∀ i j, i ∈ u → j ∈ u → i ≠ j → ¬G i j → Pair c d i j) :
    ∃ w, Chain G a w b ∧ (a::b::w).Nodup ∧ w.length = t ∧ w ⊆ u := by
  obtain ⟨l,nl,sz,sub⟩ := interiors nd ha hb ab
  have nl' := (List.nodup_cons.mp (List.nodup_cons.mp nl).2).2
  let pool := if c ∈ l then l.erase c else l.erase d
  have ps : pool.Sublist l := by unfold pool; split <;> exact List.erase_sublist ..
  have plen : t ≤ pool.length := by
    unfold pool
    split
    · rename_i mc; rw [List.length_erase_of_mem mc]; omega
    · by_cases md : d ∈ l
      · rw [List.length_erase_of_mem md]; omega
      · rw [List.erase_of_not_mem md]; omega
  let w := pool.take t
  have ws := (List.take_sublist t pool).trans ps
  have nw := nl.sublist ((ws.cons₂ b).cons₂ a)
  have len : w.length = t := by simp [w,Nat.min_eq_left plen]
  have special : (c ∉ a::b::w) ∨ (d ∉ a::b::w) ∨ Pair a b c d ∨ c = d := by
    have splitmem : ∀ v, v ∈ w → v ∈ pool := fun v hv => List.mem_of_mem_take hv
    by_cases mc : c ∈ l
    · left; intro hc
      have cp : c ∉ pool := by simpa only [pool,if_pos mc] using nl'.not_mem_erase (a := c)
      simp [List.nodup_cons] at nl
      simp at hc
      grind
    · have dp : d ∉ pool := by simpa only [pool,if_neg mc] using nl'.not_mem_erase (a := d)
      have cw : c ∉ w := fun h => mc (ws.subset h)
      have dw : d ∉ w := fun h => dp (splitmem d h)
      simp only [List.mem_cons] at *
      unfold Pair
      grind
  refine ⟨w,cliqueChain nw ?_,nw,len,fun _ m => sub (by simp [ws.subset m])⟩
  intro i j mi mj ne alt
  have si : i ∈ u := sub (((ws.cons₂ b).cons₂ a).subset mi)
  have sj : j ∈ u := sub (((ws.cons₂ b).cons₂ a).subset mj)
  apply Classical.byContradiction
  intro no
  have pair := miss i j si sj ne no
  have wn : w ≠ [] := by rintro h; simp [h] at len; omega
  unfold Pair at *
  grind

/-- The root-uniqueness assertion in Type I follows from safety, not an input. -/
theorem typeIFromSingleInside {F R B : Graph V} {q m : Nat} (p : Split V q m)
    (o : Old F R B) (no : ¬ Nonempty (Cycle R (q+1))) (sep : m+3 ≤ q)
    (one : ∀ x, x ∈ p.x → ∀ i j, i ∈ p.u → j ∈ p.u → R x i → R x j → i=j)
    (single : ∃ c d, ∀ i j, i ∈ p.u → j ∈ p.u → B i j → Pair c d i j) :
    TypeI R B p := by
  refine ⟨single,?_⟩
  obtain ⟨c,d,s⟩ := single
  intro x y i j hx hy hi hj xi yj walk
  by_cases xy : x = y
  · subst y; exact one x hx i j hi hj xi yj
  apply Classical.byContradiction
  intro ij
  obtain ⟨l,path,nn,sub⟩ := inducedSimplePath walk hx xy
  let ext := x :: l ++ [y]
  have le := size_le nn sub
  rw [p.lx] at le
  obtain ⟨w,back,nw,len,sw⟩ := shortOneFault (G := R) (c := c) (d := d) p.nu hj hi
    (Ne.symm ij) (t := q-1-ext.length) (by change 1 ≤ q-1-(x::l++[y]).length; omega)
    (by rw [p.lu]; simp [ext]; omega)
    (fun a b ha hb ne no => s _ _ ha hb ((o.2.2.1 a b ne).resolve_left no))
  have nc : (i :: ext ++ j :: w).Nodup := by
    have dis : ∀ v, v ∈ ext → v ∉ p.u := fun v hv => (p.mem v).mp (sub hv)
    have jw : (j::w).Nodup := nw.sublist (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.refl _)))
    have nn' : (ext ++ j :: w).Nodup := List.pairwise_append.mpr ⟨nn,jw,by
      intro a ha b hb eq
      subst b; simp only [List.mem_cons] at hb
      exact dis a ha (hb.elim (fun e => e ▸ hj) (sw ·))⟩
    exact List.nodup_cons.mpr ⟨by
      change i ∉ ext ++ (j :: w)
      simp only [List.mem_append,List.mem_cons,not_or]
      exact ⟨fun h => dis i h hi,ij,(List.nodup_cons.mp (List.nodup_cons.mp nw).2).1⟩,nn'⟩
  have fwd : Chain R i ext j := ⟨o.1.2 _ _ xi,chainAdd (w := []) path yj⟩
  exact no (closeChain nc (by simp [ext] at *; omega) (by omega) (chainAdd fwd back))

end A5

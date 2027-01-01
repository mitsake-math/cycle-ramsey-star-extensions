import A5Successors
namespace A5
set_option maxHeartbeats 1400000
variable {V : Type} [DecidableEq V]

/-- There is at most one vertex of S_x whose successor is in S_y. -/
theorem uniqueShiftCross {R : Graph V} (sr : Simple R) {n : Nat} (c : Cycle R n)
    (len : 3≤n) (no1 : ¬Nonempty (Cycle R (n+1))) (no2 : ¬Nonempty (Cycle R (n+2)))
    {x y : V} (ox : x∉c.s) (oy : y∉c.s) (xy : x≠y) :
    ∃ z, ∀ a, a∈c.s → R x a → R y (c.next a) → a=z := by
  obtain ⟨z,hz⟩ := pick (P := fun a => a∈c.s ∧ R x a ∧ R y (c.next a)) x (by
    intro a b aa bb ab
    exact (noShiftJoin sr c len no1 no2 ox aa.1 bb.1 ab aa.2.1 bb.2.1).2 y oy xy aa.2.2 bb.2.2)
  exact ⟨z,fun a ha ra rb => hz a ⟨ha,ra,rb⟩⟩

/-- Counting along an oriented cycle. Apart from two possible tail vertices,
each marked point has its successor in the complement. -/
theorem cycleTwoExceptions {G : Graph V} {n : Nat} (c : Cycle G n) (p : V → Bool)
    (z w : V) (except : ∀ a, a∈c.s → p a=true → p (c.next a)=true → a=z ∨ a=w) :
    (c.s.filter p).length ≤ n/2+1 := by
  let q := c.s.filter p
  let l := (q.erase z).erase w
  have nq : q.Nodup := c.nd.sublist List.filter_sublist
  have nn : l.Nodup := (nq.erase z).erase w
  have into (a : V) (m : a∈l) : a∈q := List.mem_of_mem_erase (List.mem_of_mem_erase m)
  have bound := injection nn c.next (w := c.s.filter (fun a => !(p a))) (by
    intro a ma b mb eq
    exact (c.inv _ (List.mem_filter.mp (into a ma)).1).symm.trans
      ((congrArg c.prev eq).trans (c.inv _ (List.mem_filter.mp (into b mb)).1))) (by
    intro a ma
    obtain ⟨oa,pa⟩ := List.mem_filter.mp (into a ma)
    refine List.mem_filter.mpr ⟨c.inside _ oa,?_⟩
    cases h : p (c.next a) with
    | false => rfl
    | true =>
      rcases except a oa pa h with rfl|rfl
      · exact False.elim (nq.not_mem_erase (List.mem_of_mem_erase ma))
      exact False.elim ((nq.erase _).not_mem_erase ma))
  have shrink (t : List V) (v : V) : t.length≤(t.erase v).length+1 := by
    by_cases m : v∈t
    · rw [List.length_erase_of_mem m]; omega
    rw [List.erase_of_not_mem m]; omega
  have h1 := shrink q z; have h2 := shrink (q.erase z) w
  have h3 := (cutLength c.s p).trans c.len
  change q.length + _ = n at h3
  change ((q.erase z).erase w).length ≤ _ at bound
  change q.length ≤ _
  omega

/-- Sharp union bound |S_x ∪ S_y| ≤ floor(n/2)+1. The predicate p presents
the finite vertex set, not an additional graph-theoretic condition. -/
theorem externalUnionBound {R : Graph V} (sr : Simple R) {n : Nat} (c : Cycle R n)
    (len : 3≤n) (no1 : ¬Nonempty (Cycle R (n+1))) (no2 : ¬Nonempty (Cycle R (n+2)))
    {x y : V} (ox : x∉c.s) (oy : y∉c.s) (xy : x≠y) (p : V → Bool)
    (union : ∀ a, p a = true ↔ R x a ∨ R y a) :
    (c.s.filter p).length ≤ n/2+1 := by
  obtain ⟨z,hz⟩ := uniqueShiftCross sr c len no1 no2 ox oy xy
  obtain ⟨w,hw⟩ := uniqueShiftCross sr c len no1 no2 oy ox (Ne.symm xy)
  apply cycleTwoExceptions c p z w
  intro a ma qa qb
  rcases (union a).mp qa with xa|ya <;> rcases (union (c.next a)).mp qb with xb|yb
  · exact False.elim (noConsecutiveExternal sr c len no1 ox ma xa xb)
  · exact .inl (hz a ma xa yb)
  · exact .inr (hw a ma ya xb)
  exact False.elim (noConsecutiveExternal sr c len no1 oy ma ya yb)

#print axioms uniqueShiftCross
#print axioms cycleTwoExceptions
#print axioms externalUnionBound
end A5

import A5LongestPaths
namespace A5
variable {V : Type} {G : Graph V} {U : List V} {r : V} {L : Nat}

theorem minNatWitness {P : Nat → Prop} (h : ∃n,P n) : ∃e,P e ∧ ∀j,P j → e≤j := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases prev : ∃j,j<n ∧ P j
    · obtain ⟨j,hj,pj⟩:=prev;exact ih j hj pj
    · exact ⟨n,hn,fun j pj => Nat.le_of_not_gt (fun hj => prev ⟨j,hj,pj⟩)⟩

namespace RootPath
theorem suffixCycle (p : RootPath G U r L) {e : Nat} (he : e+2≤L)
    (adj : G (p.f L) (p.f e)) : Nonempty (Cycle (OnSet G U) (L-e+1)) := by
  classical
  let q := L-e+1
  have q3 : 3≤q := by dsimp [q];omega
  let f (i : Nat) := if i<q then p.f (e+i) else p.f e
  change Nonempty (Cycle (OnSet G U) q)
  refine fromRun (L:=q) f q3 (by simp [f,show 0<q by omega]) ?_ ?_
  · intro i j hi hj eq
    simp only [f,if_pos hi,if_pos hj] at eq
    have z := p.unique _ _ (by change _ < L-e+1 at hi;omega) (by change _ < L-e+1 at hj;omega) eq
    omega
  · intro i hi
    by_cases hs : i+1<q
    · simp only [f,if_pos hi,if_pos hs,OnSet]
      have e1 : e+i<L := by dsimp [q] at hs;omega
      exact ⟨p.inside _ (by omega),p.inside _ (by omega),p.edges (e+i) e1⟩
    · have last : e+i=L := by dsimp [q] at hi hs;omega
      simp only [OnSet,f,if_pos hi,if_neg hs,last]
      exact ⟨p.inside _ (by omega),p.inside _ (by omega),adj⟩

theorem locatesNeighbor (p : RootPath G U r L) (s : Simple G)
    (maxlen : ∀j,Nonempty (RootPath G U r j) → j≤L) {v : V} (mv : v∈U)
    (e : G (p.f L) v) : ∃i,i<L ∧ p.f i=v := by
  by_cases ok : ∃i,i≤L ∧ p.f i=v
  · obtain ⟨i,hi,eq⟩ := ok
    have ne : i≠L := by rintro rfl;exact s.1 _ (eq▸e)
    exact ⟨i,by omega,eq⟩
  · have q := maxlen (L+1) ⟨p.extendPath v mv (fun i hi eq => ok ⟨i,hi,eq⟩) e⟩
    omega
end RootPath
#print axioms RootPath.suffixCycle
end A5


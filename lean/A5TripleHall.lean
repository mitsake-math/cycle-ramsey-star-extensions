import A5HallCycle
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V]
def trianglePool (u : List V) (a b d : V) := ((u.erase a).erase b).erase d
theorem poolFacts (u : List V) (nu : u.Nodup) {a b d : V} (nd : [a,b,d].Nodup) (mem : [a,b,d]⊆u) :
    (trianglePool u a b d).Nodup ∧ (trianglePool u a b d).length+3=u.length ∧
    ∀ t, t∈trianglePool u a b d ↔ t∈u ∧ t∉[a,b,d] := by
  have ma := mem (show a∈[a,b,d] by simp); have mb := mem (show b∈[a,b,d] by simp); have md := mem (show d∈[a,b,d] by simp)
  have ab : b≠a := by simp at nd; grind
  have ad : d≠a := by simp at nd; grind
  have bd : d≠b := by simp at nd; grind
  have mb' := nu.mem_erase_iff.mpr ⟨ab,mb⟩
  have md' := (nu.erase a).mem_erase_iff.mpr ⟨bd,nu.mem_erase_iff.mpr ⟨ad,md⟩⟩
  have l1 := List.length_erase_of_mem ma; have l2 := List.length_erase_of_mem mb'; have l3 := List.length_erase_of_mem md'
  have p1 := List.length_pos_of_mem ma; have p2 := List.length_pos_of_mem mb'; have p3 := List.length_pos_of_mem md'
  refine ⟨((nu.erase _).erase _).erase _,by unfold trianglePool; omega,?_⟩
  intro t
  simp only [trianglePool,((nu.erase a).erase b).mem_erase_iff,(nu.erase a).mem_erase_iff,nu.mem_erase_iff,
    List.mem_cons,List.not_mem_nil,or_false,not_or]
  grind

noncomputable def unionFlag (R : Graph V) (i j w : V) : Bool := by classical exact decide (R i w ∨ R j w)
omit [DecidableEq V] in
theorem unionFlagOk (R : Graph V) (i j w : V) : unionFlag R i j w = true ↔ R i w ∨ R j w := by
  classical
  simp [unionFlag]
noncomputable def gapChoices (R : Graph V) (pool : List V) (i j : V) := pool.filter (fun t => !(unionFlag R i j t))
noncomputable def gapOmissions (R : Graph V) (pool : List V) (i j : V) := pool.filter (unionFlag R i j)

/-- Equation (Hall) on the actual longest red cycle: for any ordering
and two distinguished gaps with at most m omissions outside the reserved
triangle, their reduced neighbour unions are equal and have size exactly m. -/
theorem diagonalHallEquation {R B : Graph V} (sr : Simple R) (sb : Simple B) (cover : ∀ i j,i≠j → R i j ∨ B i j)
    {m : Nat} (hm : 3≤m) (c : Cycle R (2*m+1)) (no1 : ¬Nonempty (Cycle R (2*m+2)))
    (no2 : ¬Nonempty (Cycle R (2*m+3))) (ban : ¬Nonempty (Cycle B (2*m+2)))
    {X : List V} (lx : X.length=m) (off : ∀ t,t∈X → t∉c.s)
    {a b d : V} (nd : [a,b,d].Nodup) (mem : [a,b,d]⊆c.s) (tri : IsCliqueOn B [a,b,d])
    (access : ∀ t,t∈X → ∀ i j,i∈[a,b,d] → j∈[a,b,d] → i≠j → B t i ∨ B t j)
    {x y : V} {zs : List V} (sub : (x::y::zs)⊆X) (nz : (x::y::zs).Nodup) (lz : zs.length+2=m)
    {i j p q : V} {rest : List (List V)}
    (arr : let U := trianglePool c.s a b d; let g := gapChoices R U
           (orderedGaps g y x zs).Perm (g i j::g p q::rest))
    (better1 : (gapOmissions R (trianglePool c.s a b d) i j).length≤m)
    (better2 : (gapOmissions R (trianglePool c.s a b d) p q).length≤m) :
    let U := trianglePool c.s a b d
    (gapOmissions R U i j).length=m ∧ (gapOmissions R U p q).length=m ∧
    (∀ t,t∈gapOmissions R U i j ↔ t∈gapOmissions R U p q) ∧
    ∀ l,l∈orderedGaps (gapChoices R U) y x zs → l⊆gapChoices R U i j := by
  classical
  let U := trianglePool c.s a b d; let g := gapChoices R U; let o := gapOmissions R U
  change (orderedGaps g y x zs).Perm (g i j::g p q::rest) at arr
  change (o i j).length≤m at better1
  change (o p q).length≤m at better2
  change (o i j).length=m ∧ (o p q).length=m ∧ (∀ t,t∈o i j ↔ t∈o p q) ∧ _
  obtain ⟨nU,lU,uf⟩ := poolFacts c.s c.nd nd mem
  have sum (i j : V) : (o i j).length+(g i j).length=U.length := cutLength U (unionFlag R i j)
  have lc := c.len
  have rr := arr.length_eq; rw [orderedLen] at rr; simp only [List.length_cons] at rr
  have om (i j : V) (mi : i∈X) (mj : j∈X) (ne : i≠j) : (o i j).length≤m+1 := by
    have bo := externalUnionBound sr c (by omega) no1 no2 (off i mi) (off j mj) ne
      (unionFlag R i j) (unionFlagOk R i j)
    have le := size_le (nU.sublist (List.filter_sublist (p:=unionFlag R i j))) (w:=c.s.filter (unionFlag R i j)) (by
      intro t mt; obtain ⟨u,yes⟩ := List.mem_filter.mp mt; exact List.mem_filter.mpr ⟨((uf t).mp u).1,yes⟩)
    change (o i j).length≤_ at le
    omega
  have edges (i j : V) (mi : i∈X) (mj : j∈X) (t : V) (mt : t∈g i j) : t∈U ∧ B i t ∧ B t j := by
    obtain ⟨mp,flag⟩ := List.mem_filter.mp mt; have old := ((uf t).mp mp).1
    have no : ¬(R i t ∨ R j t) := fun h => by have := (unionFlagOk R i j t).mpr h; simp [this] at flag
    exact ⟨mp,(cover i t (fun e => off i mi (e ▸ old))).resolve_left (fun h => no (.inl h)),
      sb.2 _ _ ((cover j t (fun e => off j mj (e ▸ old))).resolve_left (fun h => no (.inr h)))⟩
  have qual := hallCycleEquality sb (g:=g) (ins:=U) (ext:=X) edges (fun i mi mt => off i mi ((uf i).mp mt).1)
    sub nz nd (fun t mt => ⟨fun h => ((uf t).mp h).2 mt,fun h => off t h (mem mt)⟩) tri access
    (by rwa [lz]) arr (fun i j mi mj ne => ⟨nU.sublist List.filter_sublist,by
      have h := om i j mi mj ne; have s := sum i j; change U.length+3=_ at lU; omega⟩)
    (by have s := sum i j; change U.length+3=_ at lU; omega)
    (by have s := sum p q; change U.length+3=_ at lU; omega)
  change U.length+3=_ at lU
  have eqg : (g i j).length=(g p q).length := Nat.le_antisymm
    (size_le (nU.sublist List.filter_sublist) (fun _ h => (qual.2.1 _).mp h))
    (size_le (nU.sublist List.filter_sublist) (fun _ h => (qual.2.1 _).mpr h))
  refine ⟨by have := sum i j; omega,by have := sum p q; omega,?_,qual.2.2⟩
  intro t
  have nog (i j : V) : t∈o i j ↔ t∈U ∧ t∉g i j := by
    unfold o g gapOmissions gapChoices
    cases h : unionFlag R i j t <;> simp [h]
  rw [nog,nog,qual.2.1]
#print axioms diagonalHallEquation
end A5

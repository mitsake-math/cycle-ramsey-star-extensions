import A5ShiftEdges
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1500000
variable {V : Type} [DecidableEq V]

/-- A shifted pair is blue; x sees both of its endpoints, and each
other outside point sees at least one of them. -/
theorem shiftedPairData {R B : Graph V} (sr : Simple R) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L : Nat} (c : Cycle R L) (len : 3≤L) (no1 : ¬Nonempty (Cycle R (L+1))) (no2 : ¬Nonempty (Cycle R (L+2)))
    {x a b : V} (ox : x∉c.s) (ma : a∈c.s) (mb : b∈c.s) (ab : a≠b) (xa : R x a) (xb : R x b) :
    c.next a∈c.s ∧ c.next b∈c.s ∧ B (c.next a) (c.next b) ∧ B x (c.next a) ∧ B x (c.next b) ∧
    ∀ y, y∉c.s → y≠x → B y (c.next a) ∨ B y (c.next b) := by
  have na := c.inside a ma; have nb := c.inside b mb
  have eq1 := noConsecutiveExternal sr c len no1 ox ma xa
  have eq2 := noConsecutiveExternal sr c len no1 ox mb xb
  have b1 := (cover x (c.next a) (fun e => ox (e ▸ na))).resolve_left eq1
  have b2 := (cover x (c.next b) (fun e => ox (e ▸ nb))).resolve_left eq2
  refine ⟨na,nb,(shiftsPure sr cover c len no1 no2 ox ma mb ab xa xb).1.1,b1,b2,?_⟩
  intro y oy yx
  by_cases has : B y (c.next a)
  · exact .inl has
  have red := (cover y (c.next a) (fun e => oy (e ▸ na))).resolve_right has
  exact .inr ((cover y (c.next b) (fun e => oy (e ▸ nb))).resolve_left
    ((noShiftJoin sr c len no1 no2 ox ma mb ab xa xb).2 y oy (Ne.symm yx) red))

theorem separatedWithGaps {R B : Graph V} (sr : Simple R) (sb : Simple B) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L m D : Nat} (p : Split V L m) (c : Cycle R L) (pc : p.u=c.s)
    (no1 : ¬Nonempty (Cycle R (L+1))) (no2 : ¬Nonempty (Cycle R (L+2)))
    (hm : 2≤m) (len : 3≤L) (gap : Gaps B p.u p.x D) (room : 3≤m → m+2+D≤L) (safe : ¬Nonempty (Cycle B (2*m+2)))
    {x a b : V} (mx : x∈p.x) (ma : a∈c.s) (mb : b∈c.s) (ab : a≠b) (xa : R x a) (xb : R x b)
    (apart : [c.next a,c.next b,c.prev a,c.prev b].Nodup) : False := by
  have off (t : V) (mt : t∈p.x) : t∉c.s := pc ▸ (p.mem t).mp mt
  have data := shiftedPairData sr cover c (by omega) no1 no2 (off x mx) ma mb ab xa xb
  have rev := shiftedPairData sr cover (reverseCycle sr c) (by omega) no1 no2 (x:=x) (a:=a) (b:=b)
    (off x mx) ma mb ab xa xb
  change c.prev a∈c.s ∧ c.prev b∈c.s ∧ B (c.prev a) (c.prev b) ∧ B x (c.prev a) ∧ B x (c.prev b) ∧
    ∀ y, y∉c.s → y≠x → B y (c.prev a) ∨ B y (c.prev b) at rev
  apply safe (bridgeTwoEdges p sb gap hm room mx apart _
    data.2.2.1 rev.2.2.1 _ _)
  · intro i mi; rw [pc]; simp only [List.mem_cons,List.mem_nil_iff,or_false] at mi
    rcases mi with h|h|h|h <;> subst i <;> first | exact data.1 | exact data.2.1 | exact rev.1 | exact rev.2.1
  · intro i mi; simp only [List.mem_cons,List.mem_nil_iff,or_false] at mi
    rcases mi with h|h|h|h <;> subst i <;> first | exact data.2.2.2.1 | exact data.2.2.2.2.1 | exact rev.2.2.2.1 | exact rev.2.2.2.2.1
  intro y my yx
  exact ⟨data.2.2.2.2.2 y (off y my) yx,rev.2.2.2.2.2 y (off y my) yx⟩

theorem noSeparatedPair {R B : Graph V} (sr : Simple R) (sb : Simple B) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L m : Nat} (p : Split V L m) (c : Cycle R L) (pc : p.u=c.s)
    (no1 : ¬Nonempty (Cycle R (L+1))) (no2 : ¬Nonempty (Cycle R (L+2)))
    (hm : 2≤m) (room : 2*m+6≤L) (safe : ¬Nonempty (Cycle B (2*m+2)))
    {x a b : V} (mx : x∈p.x) (ma : a∈c.s) (mb : b∈c.s) (ab : a≠b) (xa : R x a) (xb : R x b)
    (apart : [c.next a,c.next b,c.prev a,c.prev b].Nodup) : False := by
  have off (t : V) (mt : t∈p.x) : t∉c.s := pc ▸ (p.mem t).mp mt
  exact separatedWithGaps sr sb cover p c pc no1 no2 hm (by omega)
    (by rw [pc]; exact switchGaps sr sb cover c (by omega) no1 no2 off) (by omega)
    safe mx ma mb ab xa xb apart

#print axioms noSeparatedPair
end A5

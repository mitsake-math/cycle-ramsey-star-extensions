import A5Medium
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1300000
variable {V : Type} [DecidableEq V]

/-- In the distance-two case, the fourth and fifth successors are
consecutive unused vertices. One is available for both exterior points.
This resolves the seven-cycle/two-outside-vertices boundary case. -/
theorem spareInTwoStep {R B : Graph V} (sr : Simple R) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L : Nat} (c : Cycle R L) (len : 7≤L) (no1 : ¬Nonempty (Cycle R (L+1)))
    {a b x y : V} (ma : a∈c.s) (mb : b∈c.s) (ox : x∉c.s) (oy : y∉c.s)
    (mid : c.next a=c.prev b) (only : ∀ i, i∈c.s → i≠a → i≠b → ¬R x i) :
    ∃ i, i∈c.s ∧ i≠c.prev a ∧ i≠c.next a ∧ i≠c.next b ∧ B x i ∧ B y i := by
  let f := iterateStep c.next a
  obtain ⟨ret,nn,_⟩ := cycleTrace c ma
  have inj := @injectionRange V f L nn
  have f0 : f 0=a := rfl
  have f1 : f 1=c.next a := rfl
  have f2 : f 2=b := (congrArg c.next mid).trans (cyclePrev c b mb).2
  have f3 : f 3=c.next b := congrArg c.next f2
  have fl : f (L-1)=c.prev a := by
    have last : c.next (f (L-1))=a := by change f ((L-1)+1)=a; rw [show L-1+1=L by omega]; exact ret
    exact (c.inv _ (traceInside c ma (L-1))).symm.trans (congrArg c.prev last)
  obtain ⟨d,dd,blue⟩ : ∃ d, (d=4 ∨ d=5) ∧ B y (f d) := by
    by_cases h : B y (f 4)
    · exact ⟨4,.inl rfl,h⟩
    have ry := (cover y (f 4) (fun e => oy (e ▸ traceInside c ma 4))).resolve_right h
    have nr := noConsecutiveExternal sr c (by omega) no1 oy (traceInside c ma 4) ry
    exact ⟨5,.inr rfl,(cover y (f 5) (fun e => oy (e ▸ traceInside c ma 5))).resolve_left nr⟩
  have old := traceInside c ma d
  have ne (i : Nat) (hi : i<L) (nd : d≠i) : f d ≠ f i := fun e => nd (inj (by omega) hi e)
  have dn0 : f d≠a := (f0 ▸ ne 0 (by omega) (by omega))
  have dn2 : f d≠b := (f2 ▸ ne 2 (by omega) (by omega))
  refine ⟨_, old, (fl ▸ ne (L-1) (by omega) (by omega)), (f1 ▸ ne 1 (by omega) (by omega)),
    (f3 ▸ ne 3 (by omega) (by omega)),?_,blue⟩
  exact (cover x (f d) (fun e => ox (e ▸ old))).resolve_left (only _ old dn0 dn2)
#print axioms spareInTwoStep
end A5

import A5SeparatedPair
namespace A5
set_option grind.warning false
variable {V : Type} [DecidableEq V]
theorem cyclePrev {R : Graph V} {L : Nat} (c : Cycle R L) (a : V) (ma : a∈c.s) :
    c.prev a∈c.s ∧ c.next (c.prev a)=a := by
  obtain ⟨i,mi,e⟩ := incoming c a ma
  have h : c.prev a=i := e ▸ c.inv i mi
  exact ⟨h ▸ mi,h ▸ e⟩

/-- Exterior endpoints of a two-step pair sit four steps apart.
When L≥7 their four shifted copies are pairwise distinct. -/
theorem endpointsTwoStep {R : Graph V} {L : Nat} (c : Cycle R L) (len : 7≤L)
    {a b : V} (ma : a∈c.s) (mb : b∈c.s) (mid : c.next a=c.prev b) :
    c.prev a ≠ c.next b ∧ [c.next (c.prev a),c.next (c.next b),c.prev (c.prev a),c.prev (c.next b)].Nodup := by
  let f := iterateStep c.next (c.prev a)
  have pa := cyclePrev c a ma; have pb := cyclePrev c b mb
  obtain ⟨ret,nn,_⟩ := cycleTrace c pa.1
  have inj := @injectionRange V f L nn
  have f1 : f 1=a := pa.2
  have f2 : f 2=c.prev b := (congrArg c.next f1).trans mid
  have f3 : f 3=b := (congrArg c.next f2).trans pb.2
  have f4 : f 4=c.next b := congrArg c.next f3
  have f5 : f 5=c.next (c.next b) := congrArg c.next f4
  have prevA : f (L-1)=c.prev (c.prev a) := by
    have e : c.next (f (L-1))=c.prev a := by
      change f ((L-1)+1)=_; rw [show L-1+1=L by omega]; exact ret
    exact (c.inv _ (traceInside c pa.1 (L-1))).symm.trans (congrArg c.prev e)
  have prevB : c.prev (c.next b)=f 3 := (c.inv b mb).trans f3.symm
  constructor
  · intro eq; have e : f 0=f 4 := eq.trans f4.symm; have := inj (by omega) (by omega) e; omega
  change [f 1,c.next (c.next b),c.prev (c.prev a),c.prev (c.next b)].Nodup
  rw [← f5,←prevA,prevB]
  have ids : ([1,5,L-1,3] : List Nat).Nodup := by simp [List.nodup_cons]; omega
  change (([1,5,L-1,3] : List Nat).map f).Nodup
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ ids
  intro i j mi mj ne eq
  have bound (i : Nat) (mi : i∈[1,5,L-1,3]) : i<L := by simp at mi; omega
  exact ne (inj (bound i mi) (bound j mj) eq)
#print axioms endpointsTwoStep
end A5

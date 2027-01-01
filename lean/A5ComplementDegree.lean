import A5Saturation
namespace A5
variable {V : Type}
theorem complementaryDegrees [DecidableEq V] (G : Graph V) (sg : Simple G) (x : V) (u : List V) (nd : u.Nodup) :
    degOn G x u+degOn (ComplementGraph G) x u+(if x∈u then 1 else 0)=u.length := by
  classical
  induction u with
  | nil => simp
  | cons a l ih =>
    obtain ⟨abs,nl⟩:=List.nodup_cons.mp nd
    have h:=ih nl
    rw [degCons,degCons]
    by_cases eq : x=a
    · subst a;simp [flagEdge,ComplementGraph,sg.1,abs] at h ⊢;omega
    · by_cases g : G x a <;> by_cases m : x∈l <;> simp [flagEdge,ComplementGraph,eq,g,m] at h ⊢ <;> omega

/-- Any counterexample to a two-colour circumference threshold can be
replaced by one in which every blue edge has blue degree sum at least N-1.
No Ramsey, pancyclicity or graph/complement theorem is used. -/
theorem saturatedCounterexample (H : Host V) {G : Graph V} (sg : Simple G) {d : Nat} (hd : 3≤d)
    (red : NoLarge G H.all d) (blue : NoLarge (ComplementGraph G) H.all d) :
    ∃D : Graph V, Simple D ∧ NoLarge D H.all d ∧ NoLarge (ComplementGraph D) H.all d ∧
      ∀a b,ComplementGraph D a b →
        H.all.length≤degOn (ComplementGraph D) a H.all+degOn (ComplementGraph D) b H.all+1 := by
  classical
  obtain ⟨D,sd,sub,ban,low⟩ := maximalLowDegree H sg hd red
  refine ⟨D,sd,ban,?_,?_⟩
  · rintro n hn ⟨c⟩
    exact blue n hn (weakenCycle c (fun a b h => ⟨h.1,h.2.1,h.2.2.1,fun g => h.2.2.2 (sub a b g)⟩))
  · intro a b edge
    have A := complementaryDegrees D sd a H.all H.nd
    have B := complementaryDegrees D sd b H.all H.nd
    simp only [if_pos (H.full _)] at A B
    have z:=low a b edge.1 edge.2;omega
#print axioms saturatedCounterexample
end A5


import A5BrandtTriangle
namespace A5
variable {V:Type} [DecidableEq V] {G:Graph V}
omit [DecidableEq V] in
theorem shiftPreserves {L:Nat} (c:Cycle G L) (q:Nat) :
    (∀t,t∈c.s → iterateStep c.next t q∈c.s) ∧ Sep (fun t=>iterateStep c.next t q) c.s :=by
  induction q with
  | zero =>exact ⟨fun _ m=>m,fun _ _ _ _ e=>e⟩
  | succ q ih =>
    refine ⟨fun t m=>c.inside _ (ih.1 t m),fun t mt v mv e=>ih.2 t mt v mv ?_⟩
    exact (c.inv _ (ih.1 t mt)).symm.trans ((congrArg c.prev e).trans (c.inv _ (ih.1 v mv)))

theorem denseRimShift {L:Nat} (c:Cycle G L) (p:V→Bool) (q:Nat) (heavy:L<2*(c.s.filter p).length) :
    ∃i,i∈c.s ∧ p i=true ∧ p (iterateStep c.next i q)=true :=by
  apply Classical.byContradiction;intro no
  obtain ⟨ins,inj⟩:=shiftPreserves c q
  have count:=injection (c.nd.filter p) (w:=c.s.filter (fun i=> !(p i))) (fun i=>iterateStep c.next i q)
    (fun i mi j mj=>inj i (List.mem_filter.mp mi).1 j (List.mem_filter.mp mj).1) (fun i mi=>by
      obtain ⟨m,h⟩:=List.mem_filter.mp mi
      apply List.mem_filter.mpr;refine ⟨ins i m,?_⟩
      cases e:p (iterateStep c.next i q) with
      | false => rfl
      | true => exact False.elim (no ⟨i,m,h,e⟩))
  have eq:=(cutLength c.s p).trans c.len;omega

/-- On an L-cycle a vertex off the rim adjacent to strictly more than half
the rim creates every cycle length 3 through L+1. -/
theorem heavyOutsidePancyclic (sg:Simple G) {L:Nat} (c:Cycle G L) {u:V} (away:u∉c.s)
    (heavy:L<2*degOn G u c.s) {d:Nat} (lo:3≤d) (hi:d≤L+1) : Nonempty (Cycle G d) :=by
  let q:=L+2-d
  have qpos:1≤q:=by dsimp [q];omega
  have qlt:q<L:=by dsimp [q];omega
  obtain ⟨a,ma,xa,xb⟩:=denseRimShift c (flagEdge G u) q heavy
  have lq:L-q+1+[u].length=d:=by simp [q];omega
  rw [←lq];exact replaceArc c ma qpos qlt [u] (by simp) (by intro t h;simp at h;exact h▸away)
    ⟨sg.2 _ _ ((flagEdge_iff ..).mp xa),(flagEdge_iff ..).mp xb⟩ (by omega)
#print axioms heavyOutsidePancyclic
end A5


import A5StructuralClosure
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V]
omit [DecidableEq V] in
theorem ordinarySafe {G : Graph V} (sg : Simple G) {n d : Nat} (nr : ¬Nonempty (Cycle G n))
    (nb : ¬Nonempty (Cycle (ComplementGraph G) d)) :
    Safe (fun _ _ => False) G (ComplementGraph G) n d := by
  refine ⟨sg,⟨fun i h => h.1 rfl,fun i j h => ⟨Ne.symm h.1,fun e => h.2 (sg.2 _ _ e)⟩⟩,
    ?_,fun i j => ⟨False.elim,fun h => h.2.2 h.1⟩,nr,nb⟩
  intro i j ne
  by_cases e : G i j;exact .inl e
  exact .inr ⟨ne,e⟩

/-- An independent derivation of the whole even/even Ramsey upper
bound from Brandt and the graph/complement circumference bound. The
induction uses the checked alternating-cycle construction twice. -/
theorem evenRamseyFromCircumference (br : BrandtInput V) (fls : ComplementCircInput V) : EvenRamseyInput V := by
  intro H G sg q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro k hk even le size
    by_cases red : Nonempty (Cycle G q)
    · exact .inl red
    by_cases blue : Nonempty (Cycle (ComplementGraph G) (2*k))
    · exact .inr blue
    exfalso
    have safe := ordinarySafe sg red blue
    by_cases eq : q=2*k
    · subst q
      obtain ⟨L,lb,mono⟩ := fls H G sg (by omega)
      exact diagonalNoLong br hk safe L (by omega) mono
    have short : Nonempty (Cycle G (q-2)) := (ih (q-2) (by omega) k hk (by omega) (by omega) (by omega)).resolve_right blue
    have more := noNextEven br hk even le safe
    have step (n : Nat) (lo : 2*k≤n) (upper : n+k≤H.all.length) (c : Cycle G n)
        (no2 : ¬Nonempty (Cycle G (n+2))) : Nonempty (Cycle G (n+1)) := by
      apply Classical.byContradiction;intro no
      obtain ⟨w,nw,lw,off⟩ := outside H c.nd
      have len := c.len
      exact blue (alternatingBlueCycle sg safe.2.1 safe.2.2.1 hk lo c no no2 nw (fun t mt => (off t).mp mt) (by omega))
    obtain ⟨c⟩ := short
    have h := step (q-2) (by omega) (by omega) c (by rwa [show q-2+2=q by omega])
    rw [show q-2+1=q-1 by omega] at h
    obtain ⟨c'⟩ := h
    have h' := step (q-1) (by omega) (by omega) c' (by rwa [show q-1+2=q+1 by omega])
    exact red (by rwa [show q-1+1=q by omega] at h')

/-- The star-extension main formula with just three named graph-theory
parameters. The Ramsey bound is derived internally, not imported. -/
theorem mainFromDensityAndCircumference (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (br : BrandtInput V) (eg : EGInput V) (fls : ComplementCircInput V) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) :=
  mainFromClassical H sf hk hn order br eg (evenRamseyFromCircumference br fls) fls
#print axioms evenRamseyFromCircumference
#print axioms mainFromDensityAndCircumference
#check mainFromDensityAndCircumference
end A5

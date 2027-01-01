import A5OddChords
namespace A5
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem iterateAdd (f : V→V) (a : V) (i j : Nat) :
    iterateStep f (iterateStep f a i) j = iterateStep f a (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

private def key (L i : Nat) := if i=0 ∨ i=L-1 then 0 else if 2*i<L then 2*i+1 else 2*i+2-L

private theorem keyBounds {L i : Nat} (even : L%2=0) (big : 6≤L) (lt : i<L-1) : key L i < L := by
  unfold key; split <;> first | split <;> omega | omega

private theorem keyInjective {L i j : Nat} (even : L%2=0) (_lo : 6≤L) (li : i<L-1) (lj : j<L-1)
    (same : key L i=key L j) : i=j := by
  unfold key at same
  split at same <;> split at same <;> first | omega | split at same <;> first | omega | split at same <;> omega

private theorem keyStep {L i : Nat} (even : L%2=0) (big : 6≤L) (lt : i<L-1) :
    ∃ d, (d=2 ∨ d=3) ∧ (key L (i+1)=key L i+d ∨ L+key L (i+1)=key L i+d) := by
  by_cases triple : i=0 ∨ 2*i+2=L
  · refine ⟨3,.inr rfl,?_⟩
    unfold key; split <;> split <;> first | omega | split <;> first | omega | split <;> omega
  refine ⟨2,.inl rfl,?_⟩
  unfold key; split <;> split <;> first | omega | split <;> first | omega | split <;> omega

/-- If an even red cycle lacks red cycles one and two shorter, its
distance-two and distance-three chords give a blue cycle missing exactly one vertex. -/
theorem evenBlueOneShort {R B : Graph V} (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L : Nat} (c : Cycle R L) (big : 6≤L) (even : L%2=0)
    (n1 : ¬Nonempty (Cycle R (L-1))) (n2 : ¬Nonempty (Cycle R (L-2))) :
    Nonempty (Cycle (OnSet B c.s) (L-1)) := by
  obtain ⟨a,ma,_⟩ := fresh (bans:=[]) c.nd (by simp [c.len]; omega)
  let f := iterateStep c.next a
  obtain ⟨rt,nn,_⟩ := cycleTrace c ma
  have rt : f L=f 0 := rt
  have period (t : Nat) : f (L+t)=f t := by
    induction t with
    | zero => simpa using rt
    | succ t ih => exact congrArg c.next ih
  let g (i : Nat) := f (key L i)
  refine fromRun g (by omega) (by simp [g,key]) ?_ ?_
  · intro i j li lj eq
    exact keyInjective even big li lj (injectionRange nn (keyBounds even big li) (keyBounds even big lj) eq)
  intro i lt
  obtain ⟨d,hd,step⟩ := keyStep even big lt
  have mi := traceInside c ma (key L i)
  have chord := forcedChord cover c (d:=d) (by omega) (by omega) (by omega) (by
    rcases hd with rfl|rfl
    · rwa [show L-2+1=L-1 by omega]
    rwa [show L-3+1=L-2 by omega]) mi
  refine ⟨mi,traceInside c ma _,?_⟩
  have eq : g (i+1)=f (key L i+d) := by
    rcases step with s|s
    · exact congrArg f s
    exact (period (key L (i+1))).symm.trans (congrArg f s)
  change B (f (key L i)) (g (i+1))
  rw [eq]
  change B (iterateStep c.next a (key L i)) (iterateStep c.next a (key L i + d))
  rw [← iterateAdd c.next a (key L i) d]
  exact chord
#print axioms evenBlueOneShort
end A5



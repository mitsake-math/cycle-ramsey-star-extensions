import A5CriticalStep
namespace A5
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem simpleComplement {G : Graph V} (sg : Simple G) : Simple (ComplementGraph G) :=
  ⟨fun _ h => h.1 rfl,fun _ _ h => ⟨Ne.symm h.1,fun e => h.2 (sg.2 _ _ e)⟩⟩

omit [DecidableEq V] in
theorem coverComplement (G : Graph V) (a b : V) (ne : a≠b) : G a b ∨ ComplementGraph G a b := by
  by_cases h:G a b;exact .inl h;exact .inr ⟨ne,h⟩

/-- This asymmetric Ramsey input concerns the preceding short target 2k,
not 2k+2 on both sides. -/
def PreviousRam (_H : Host V) (k : Nat) := ∀G : Graph V,Simple G →
  Nonempty (Cycle G (2*k+2)) ∨ Nonempty (Cycle (ComplementGraph G) (2*k))

theorem circumferenceAtCritical (H : Host V) {k : Nat} (hk : 3≤k) (sz : H.all.length=3*k+1)
    (previous : PreviousRam H k) (G : Graph V) (sg : Simple G) :
    ∃L,2*k+1≤L ∧ Mono G (ComplementGraph G) L := by
  apply Classical.byContradiction;intro none
  have red : NoLarge G H.all (2*k+1) := by
    rintro n hn ⟨c⟩;exact none ⟨n,hn,.inl (weakenCycle c (fun _ _ h => h.2.2))⟩
  have blue : NoLarge (ComplementGraph G) H.all (2*k+1) := by
    rintro n hn ⟨c⟩;exact none ⟨n,hn,.inr (weakenCycle c (fun _ _ h => h.2.2))⟩
  obtain ⟨D,sd,nr,nb,high⟩:=saturatedCounterexample H sg (by omega) red blue
  have banD (n : Nat) (lo : 2*k+1≤n) (c : Cycle D n) : False := nr n lo (fullSupport H c)
  have maxi : MaxCycleAt (ComplementGraph D) (2*k) := by
    rintro n lo ⟨c⟩;exact nb n (by omega) (fullSupport H c)
  rcases previous D sd with hit|hit
  · obtain ⟨c⟩:=hit;exact banD _ (by omega) c
  · obtain ⟨c⟩:=hit
    obtain ⟨z⟩:=criticalCircumferenceStep c sd (simpleComplement sd) (coverComplement D) hk sz maxi high
    exact banD _ (by omega) z

theorem diagonalFromPrevious (H : Host V) {k : Nat} (hk : 4≤k)
    (sz : H.all.length=CriticalSize (2*k) k) (br : BrandtInput V)
    (prev : PreviousRam H (k-1)) (F : Graph V) : DiagonalPartition F k := by
  intro R B s
  have sv : H.all.length=3*(k-1)+1 := by
    have par : (2*k)%2=0 := by omega
    simp [CriticalSize,par] at sz;omega
  obtain ⟨L,long,mono⟩:=circumferenceAtCritical H (by omega : 3≤k-1) sv prev R s.1
  have mono' : Mono R B L := mono.imp id (fun h => h.elim (fun c => weakenCycle c (fun a b e => (s.2.2.1 a b e.1).resolve_left e.2)))
  have ban:=diagonalNoLong br (by omega : 3≤k) s
  have eq : L=2*k-1 := by
    have bad : ¬2*k≤L := fun hi => ban L hi mono'
    omega
  rw [eq] at mono'
  rcases mono' with a|b
  · exact a.elim (fun c => partitionFromLongest H hk sz s c ban)
  · exact (b.elim (fun c => partitionFromLongest H hk sz (swapSafe s) c (fun l h m => ban l h m.symm))).symm
#print axioms circumferenceAtCritical
#print axioms diagonalFromPrevious
end A5



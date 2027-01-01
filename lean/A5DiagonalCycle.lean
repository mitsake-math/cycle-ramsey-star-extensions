import A5EvenChords
import A5Classical
namespace A5
set_option grind.warning false
variable {V : Type} [DecidableEq V]
def Mono (R B : Graph V) (L : Nat) := Nonempty (Cycle R L) ∨ Nonempty (Cycle B L)

def ComplementCircInput (V : Type) := ∀ (H : Host V) (G : Graph V), Simple G → 6≤H.all.length →
  ∃ L, 2*H.all.length≤3*L ∧ Mono G (ComplementGraph G) L

omit [DecidableEq V] in
theorem swapSafe {F R B : Graph V} {d : Nat} (h : Safe F R B d d) : Safe F B R d d :=
  ⟨h.2.1,h.1,fun a b ne => (h.2.2.1 a b ne).symm,fun a b => (h.2.2.2.1 a b).trans and_comm,
    h.2.2.2.2.2,h.2.2.2.2.1⟩

theorem oddAboveTarget (br : BrandtInput V) {F R B : Graph V} {d L : Nat} (s : Safe F R B d d)
    (big : 6≤d) (len : d<L) (odd : L%2=1) (c : Cycle R L) (prev : ¬Nonempty (Cycle R (L-1))) : False := by
  have lc := c.len
  have red := ownSupport c
  have blue := oddBlueOnSameSet s.2.2.1 c (by omega) odd prev
  have total := pairCoverage s.2.2.1 c.s c.nd
  by_cases half : pairsN c.s.length≤2*edgeCount R c.s
  · obtain ⟨r⟩ := br R c.s s.1 c.nd (by omega) (oddNotBip odd red)
      (brandtArithmetic _ _ (by omega) half) L d red (by omega) (by omega)
    exact s.2.2.2.2.1 (weakenCycle r (fun _ _ e => e.2.2))
  obtain ⟨b⟩ := br B c.s s.2.1 c.nd (by omega) (oddNotBip odd blue)
    (brandtArithmetic _ _ (by omega) (by omega)) L d blue (by omega) (by omega)
  exact s.2.2.2.2.2 (weakenCycle b (fun _ _ e => e.2.2))

theorem diagonalNoLong (br : BrandtInput V) {F R B : Graph V} {k : Nat} (hk : 3≤k)
    (s : Safe F R B (2*k) (2*k)) : ∀ L, 2*k≤L → ¬Mono R B L := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro lo
    by_cases eq : L=2*k
    · subst L; exact fun h => h.elim s.2.2.2.2.1 s.2.2.2.2.2
    have one : ¬Mono R B (L-1) := ih _ (by omega) (by omega)
    intro mono
    unfold Mono at mono
    by_cases odd : L%2=1
    · rcases mono with hc|hc
      · exact hc.elim (fun c => oddAboveTarget br s (by omega) (by omega) odd c (fun h => one (.inl h)))
      exact hc.elim (fun c => oddAboveTarget br (swapSafe s) (by omega) (by omega) odd c (fun h => one (.inr h)))
    have two : ¬Mono R B (L-2) := ih _ (by omega) (by omega)
    rcases mono with hc|hc
    · obtain ⟨c⟩ := hc
      obtain ⟨b⟩ := evenBlueOneShort s.2.2.1 c (by omega) (by omega) (fun h => one (.inl h)) (fun h => two (.inl h))
      exact one (.inr (weakenCycle b (fun _ _ e => e.2.2)))
    obtain ⟨c⟩ := hc
    obtain ⟨r⟩ := evenBlueOneShort (swapSafe s).2.2.1 c (by omega) (by omega) (fun h => one (.inr h)) (fun h => two (.inr h))
    exact one (.inl (weakenCycle r (fun _ _ e => e.2.2)))

/-- The longest monochromatic cycle has exactly the one-short length,
up to choosing its colour. Only the two named external inputs appear. -/
theorem diagonalNearCycle (br : BrandtInput V) (fls : ComplementCircInput V) (H : Host V)
    {F R B : Graph V} {k : Nat} (hk : 3≤k) (order : H.all.length=CriticalSize (2*k) k)
    (s : Safe F R B (2*k) (2*k)) :
    Mono R B (2*k-1) ∧ (∀ L, 2*k≤L → ¬Mono R B L) := by
  have eq : (2*k)%2=0 := by omega
  simp [CriticalSize,eq] at order
  have ban := diagonalNoLong br hk s
  obtain ⟨L,lower,circ⟩ := fls H R s.1 (by omega)
  have m : Mono R B L := by
    unfold Mono at circ
    rcases circ with cr|blue; exact .inl cr
    obtain ⟨c⟩ := blue
    exact .inr (weakenCycle c (fun a b e => (s.2.2.1 a b e.1).resolve_left e.2))
  have cap : L<2*k := Nat.lt_of_not_ge (fun h => ban L h m)
  have target : L=2*k-1 := by omega
  exact ⟨target ▸ m,ban⟩
#print axioms diagonalNoLong
#print axioms diagonalNearCycle
end A5



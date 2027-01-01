import A5DensityTransport
namespace A5
variable {V : Type} [DecidableEq V]

/-- The ordinary even/even Ramsey upper bound from Brandt alone. -/
theorem evenRamseyFromBrandt (br : BrandtInput V) : EvenRamseyInput V := by
  intro H G sg q k hk even le size
  have bs (m : Nat) (bound : m≤3*k-2) : BrandtInput (Fin m) := by
    have room : m≤H.all.length := by omega
    exact brandtPullback (entry H.all room) (entryInj H.nd room) br
  exact evenAtFromDiag br hk (diagonalRamseyInduction k hk bs V) H G sg q even le size

/-- All cases of the original main formula with only Brandt's weak
pancyclicity statement on this same vertex type as an external parameter. -/
theorem mainFromBrandt (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (br : BrandtInput V) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) :=
  by
    have ram:=evenRamseyFromBrandt br
    apply mainFromCycleInputs H sf hk hn order
    · intro h;exact nearFromClassical br (erdosGallaiProved V) ram H hk h order
    · intro eq four;subst n
      apply diagonalFromPrevious H four order br _ F
      intro D sd
      have ev : (2*k)%2=0 :=by omega
      have sz : H.all.length=3*k-2 := by simp [CriticalSize,ev] at order;omega
      exact ram H D sd (2*(k-1)+2) (k-1) (by omega) (by omega) (by omega) (by omega)
#print axioms evenRamseyFromBrandt
#print axioms mainFromBrandt
#check mainFromBrandt
end A5

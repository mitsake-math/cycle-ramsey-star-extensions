import A5ErdosGallai
namespace A5
variable {V : Type} [DecidableEq V]
/-- Main theorem assuming only Brandt and the graph/complement circumference bound. -/
theorem mainFromBrandtAndComplement (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (br : BrandtInput V) (fls : ComplementCircInput V) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) :=
  mainFromDensityAndCircumference H sf hk hn order br (erdosGallaiProved V) fls
#print axioms mainFromBrandtAndComplement
end A5

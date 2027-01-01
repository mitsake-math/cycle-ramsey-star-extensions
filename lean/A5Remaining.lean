import A5BlueBipartite
import A5Alternate
namespace A5
variable {V : Type} [DecidableEq V]
/-- Only the residual general-cycle problem. On odd orders both colour
graphs can be assumed nonbipartite; on even target lengths no such reduction
is asserted. The balanced alternative does not occur in the residual problem. -/
def ResidualPartition (F : Graph V) (n k : Nat) :=
  ∀ R B, Safe F R B n (2*k) → (n%2=1 → ¬BipartiteOn R ∧ ¬BipartiteOn B) →
    (n%2=0 ∨ 3*k≤n) ∧ (Nonempty (RawLarge R n k) ∨ (n=2*k ∧ Nonempty (RawLarge B n k)))

theorem startFromResidual (H : Host V) {F : Graph V} {k n : Nat}
    (hk : 3≤k) (hn : 2*k≤n) (order : H.all.length=CriticalSize n k)
    (left : ResidualPartition F n k) : PartitionStart F n k := by
  intro R B s
  by_cases odd : n%2=1
  · by_cases red : BipartiteOn R
    · obtain ⟨lim,t⟩ := redBipartiteBalanced H hk odd order s red
      exact .inl ⟨odd,lim,t⟩
    by_cases blue : BipartiteOn B
    · obtain ⟨lim,r⟩ := blueBipartiteRaw H hk (by omega) odd order s blue
      exact .inr ⟨.inr lim,.inl r⟩
    exact .inr (left R B s (fun _ => ⟨red,blue⟩))
  exact .inr (left R B s (fun o => False.elim (odd o)))
#print axioms startFromResidual
end A5

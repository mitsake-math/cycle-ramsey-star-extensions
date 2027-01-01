import A5Density
import A5Milestone3
namespace A5
set_option grind.warning false
variable {V : Type} [DecidableEq V]

def ComplementGraph (G : Graph V) : Graph V := fun a b => a≠b ∧ ¬G a b
/-- Upper half of the standard even–even ordinary cycle Ramsey formula:
R(C_q,C_2k)≤q+k-1 for even q≥2k, k≥3. Only a graph and its ordinary
complement appear in this external input, not wild edges or partitions. -/
def EvenRamseyInput (V : Type) := ∀ (H : Host V) (G : Graph V), Simple G →
  ∀ q k, 3≤k → q%2=0 → 2*k≤q → q+k-1≤H.all.length →
    Nonempty (Cycle G q) ∨ Nonempty (Cycle (ComplementGraph G) (2*k))

omit [DecidableEq V] in
theorem coverRamsey (ram : EvenRamseyInput V) (H : Host V) {F R B : Graph V} {q n k : Nat}
    (hk : 3≤k) (even : q%2=0) (lt : 2*k≤q) (size : q+k-1≤H.all.length) (s : Safe F R B n (2*k)) :
    Nonempty (Cycle R q) := by
  apply (ram H R s.1 q k hk even lt size).resolve_right
  rintro ⟨c⟩
  exact s.2.2.2.2.2 (weakenCycle c (fun a b h => (s.2.2.1 a b h.1).resolve_left h.2))

omit [DecidableEq V] in
theorem fullSupport (H : Host V) {G : Graph V} {L : Nat} (c : Cycle G L) :
    Nonempty (Cycle (OnSet G H.all) L) :=
  weakenCycle c (fun a b e => ⟨H.full a,H.full b,e⟩)

omit [DecidableEq V] in
theorem biFull (H : Host V) {G : Graph V} (no : ¬BipartiteOn G) : ¬BipartiteOn (OnSet G H.all) := by
  rintro ⟨f,h⟩; exact no ⟨f, fun a b e => h a b ⟨H.full a,H.full b,e⟩⟩

theorem egThreshold (t k : Nat) (hk : 3≤k) (large : 4*k-2≤t) : (t-1)*(2*k-1)≤pairsN t := by
  have cap : 2*(2*k-1)≤t := by omega
  have le := Nat.mul_le_mul_right (t-1) cap
  have eq := pairsTwice t
  rw [Nat.mul_assoc] at le
  rw [Nat.mul_comm (2*k-1) (t-1)] at le
  omega

/-- For odd n, once both colours are nonbipartite, any red cycle of
length n+1 contradicts the two classical density statements alone. -/
theorem noNextOdd (br : BrandtInput V) (eg : EGInput V) (H : Host V) {F R B : Graph V} {n k : Nat}
    (hk : 3≤k) (hn : 2*k≤n) (odd : n%2=1) (order : H.all.length=CriticalSize n k)
    (s : Safe F R B n (2*k)) (rn : ¬BipartiteOn R) (bn : ¬BipartiteOn B) :
    ¬Nonempty (Cycle R (n+1)) := by
  simp [CriticalSize,odd] at order
  have large : 4*k-2≤H.all.length := order ▸ Nat.le_max_right _ _
  have total := pairCoverage s.2.2.1 H.all H.nd
  by_cases half : pairsN H.all.length≤2*edgeCount R H.all
  · rintro ⟨c⟩
    obtain ⟨d⟩ := br R H.all s.1 H.nd (by omega) (biFull H rn) (brandtArithmetic _ _ (by omega) half)
      (n+1) n (fullSupport H c) (by omega) (by omega)
    exact s.2.2.2.2.1 (weakenCycle d (fun _ _ e => e.2.2))
  have more : pairsN H.all.length<2*edgeCount B H.all := by omega
  obtain ⟨L,dL,c⟩ := eg B H.all s.2.1 H.nd (2*k) (by omega) (Nat.lt_of_le_of_lt (egThreshold _ _ hk large) more)
  obtain ⟨d⟩ := br B H.all s.2.1 H.nd (by omega) (biFull H bn)
    (brandtArithmetic _ _ (by omega) (by omega)) L (2*k) c (by omega) dL
  exact False.elim (s.2.2.2.2.2 (weakenCycle d (fun _ _ e => e.2.2)))

theorem nearFromClassical (br : BrandtInput V) (eg : EGInput V) (ram : EvenRamseyInput V)
    (H : Host V) {F : Graph V} {n k : Nat} (hk : 3≤k) (hn : 2*k<n)
    (order : H.all.length=CriticalSize n k) : NearCycleInput F n k := by
  intro R B s hard
  have floor := @criticalFloor k n
  by_cases odd : n%2=1
  · obtain ⟨rn,bn⟩ := hard odd
    exact ⟨coverRamsey ram H hk (by omega) (by omega) (by omega) s,noNextOdd br eg H hk (by omega) odd order s rn bn⟩
  have ev : n%2=0 := by omega
  have two : 2*k+2≤n := by omega
  have short : Nonempty (Cycle R (n-2)) := coverRamsey ram H hk (by omega) (by omega) (by omega) s
  exact ⟨promoteShortCycle H hk two order s short,noNextEven br hk ev (by omega) s⟩

#print axioms nearFromClassical
end A5


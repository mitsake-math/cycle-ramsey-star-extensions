import A5OddChords
namespace A5
set_option grind.warning false
variable {V : Type} [DecidableEq V]

noncomputable def flagEdge (G : Graph V) (a b : V) : Bool := by classical exact decide (G a b)
omit [DecidableEq V] in
@[simp] theorem flagEdge_iff (G : Graph V) (a b : V) : flagEdge G a b=true ↔ G a b := by classical simp [flagEdge]
noncomputable def edgeCount (G : Graph V) : List V → Nat
  | [] => 0
  | a::l => (l.filter (flagEdge G a)).length + edgeCount G l

def pairsN : Nat → Nat | 0 => 0 | n+1 => n + pairsN n
theorem pairsTwice (n : Nat) : 2*pairsN n=n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Nat.add_sub_cancel,pairsN,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at ih ⊢
      omega

theorem pairCoverage {R B : Graph V} (cover : ∀ a b, a≠b → R a b ∨ B a b)
    (u : List V) (nd : u.Nodup) : pairsN u.length ≤ edgeCount R u + edgeCount B u := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    obtain ⟨out,nn⟩ := List.nodup_cons.mp nd
    have tail := ih nn
    have eq := cutLength l (flagEdge R a)
    have le := size_le (nn.sublist (List.filter_sublist (p:= fun i => !(flagEdge R a i))))
      (w:=l.filter (flagEdge B a)) (by
        intro i mi; obtain ⟨m,h⟩ := List.mem_filter.mp mi
        have nr : ¬R a i := fun e => by simp [(flagEdge_iff R a i).mpr e] at h
        exact List.mem_filter.mpr ⟨m,(flagEdge_iff B a i).mpr ((cover a i (fun e => out (e ▸ m))).resolve_left nr)⟩)
    simp only [List.length_cons,pairsN,edgeCount]; omega

/-- More than the Brandt threshold (t−1)^2/4+1 follows already
from at least one half of all possible edges when t≥6. -/
theorem brandtArithmetic (t e : Nat) (lower : 6≤t) (half : pairsN t≤2*e) :
    (t-1)*(t-1)+4<4*e := by
  have id := pairsTwice t
  have dt : t*(t-1)=(t-1)*(t-1)+(t-1) := by
    calc t*(t-1)=(t-1+1)*(t-1) := congrArg (fun v => v*(t-1)) (by omega)
         _=_ := by simp [Nat.add_mul]
  omega

/-- The precise classical weak-pancyclicity implication used from
Brandt (1997); stated as a parameter, not as a declared theorem. -/
def BrandtInput (V : Type) := ∀ (G : Graph V) (u : List V), Simple G → u.Nodup → 6≤u.length →
    ¬BipartiteOn (OnSet G u) → (u.length-1)*(u.length-1)+4<4*(edgeCount G u) →
    ∀ L d, Nonempty (Cycle (OnSet G u) L) → 3≤d → d≤L → Nonempty (Cycle (OnSet G u) d)

/-- Erdős–Gallai circumference bound for the indicated induced graph,
in doubled integer form. This file does not postulate or prove the external result. -/
def EGInput (V : Type) := ∀ (G : Graph V) (u : List V), Simple G → u.Nodup →
    ∀ d, 3≤d → (u.length-1)*(d-1)<2*(edgeCount G u) →
        ∃ L, d≤L ∧ Nonempty (Cycle (OnSet G u) L)

theorem oddNotBip {G : Graph V} {L : Nat} (odd : L%2=1) (cy : Nonempty (Cycle G L)) : ¬BipartiteOn G := by
  rintro ⟨f,edges⟩; obtain ⟨c⟩ := cy
  have h := evenCycle c f (fun i mi => edges i _ (c.edge i mi)); omega

theorem noNextEven (br : BrandtInput V) {F R B : Graph V} {n k : Nat} (hk : 3≤k) (even : n%2=0)
    (hn : 2*k≤n) (s : Safe F R B n (2*k)) : ¬Nonempty (Cycle R (n+1)) := by
  rintro ⟨c⟩
  have hc := c.len
  have red := ownSupport c
  have odd : (n+1)%2=1 := by omega
  have blue := oddBlueOnSameSet s.2.2.1 c (by omega) odd (by simpa using s.2.2.2.2.1)
  have total := pairCoverage s.2.2.1 c.s c.nd
  by_cases half : pairsN c.s.length≤2*edgeCount R c.s
  · obtain ⟨d⟩ := br R c.s s.1 c.nd (by omega) (oddNotBip odd red)
      (brandtArithmetic _ _ (by omega) half) (n+1) n red (by omega) (by omega)
    exact s.2.2.2.2.1 (weakenCycle d (fun _ _ e => e.2.2))
  obtain ⟨d⟩ := br B c.s s.2.1 c.nd (by omega) (oddNotBip odd blue)
    (brandtArithmetic _ _ (by omega) (by omega)) (n+1) (2*k) blue (by omega) (by omega)
  exact s.2.2.2.2.2 (weakenCycle d (fun _ _ e => e.2.2))
#print axioms noNextEven
end A5

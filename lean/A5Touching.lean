import A5ExchangeColour
namespace A5
variable {V : Type} [DecidableEq V]
def TouchingTriple {R : Graph V} {L : Nat} (c : Cycle R L) := ∃ x a b d,
    x∉c.s ∧ a∈c.s ∧ b∈c.s ∧ d∈c.s ∧ a≠b ∧ a≠d ∧ b≠d ∧ R x a ∧ R x b ∧ R x d ∧
    ∃ y p, y∉c.s ∧ p∈c.s ∧ R x p ∧ (R y (c.next p) ∨ R y (c.prev p))
def TouchingInput (F : Graph V) (k : Nat) := ∀ R B, Safe F R B (2*k) (2*k) →
    ∀ c : Cycle R (2*k-1), (∀ L, 2*k≤L → ¬Mono R B L) → TouchingTriple c →
    Nonempty (RawLarge R (2*k) k) ∨ Nonempty (RawLarge B (2*k) k)

omit [DecidableEq V] in
private theorem castCycle {R : Graph V} {n m : Nat} (c : Cycle R n) (e : n=m) :
    let d : Cycle R m := e ▸ c; d.s=c.s ∧ d.next=c.next ∧ d.prev=c.prev := by subst m;exact ⟨rfl,rfl,rfl⟩

theorem tripleFromTouching (H : Host V) {F : Graph V} {k : Nat} (hk : 4≤k) (order : H.all.length=CriticalSize (2*k) k)
    (rest : TouchingInput F k) : TriplePartitionInput F k := by
  intro R B s c ban triple
  obtain ⟨x,a,b,d,ox,ma,mb,md,ab,ad,bd,xa,xb,xd⟩ := triple
  by_cases touch : ∃ y p, y∉c.s ∧ p∈c.s ∧ R x p ∧ (R y (c.next p) ∨ R y (c.prev p))
  · exact rest R B s c ban ⟨x,a,b,d,ox,ma,mb,md,ab,ad,bd,xa,xb,xd,touch⟩
  right
  cases k with
  | zero => omega
  | succ m =>
    have hc : 2*(m+1)-1=2*m+1 := by omega
    let cs : Cycle R (2*m+1) := hc ▸ c
    have same : cs.s=c.s := (castCycle c hc).1
    have next : cs.next=c.next := (castCycle c hc).2.1
    have prev : cs.prev=c.prev := (castCycle c hc).2.2
    obtain ⟨X,nx,lx,iff⟩ := outside H c.nd
    have sz : H.all.length=3*m+1 := by
      have par : (2*(m+1))%2=0 := by omega
      simp [CriticalSize,par] at order; omega
    have cc := c.len
    have no1 : ¬Nonempty (Cycle R (2*m+2)) := fun t => ban _ (by omega) (.inl t)
    have no2 : ¬Nonempty (Cycle R (2*m+3)) := fun t => ban _ (by omega) (.inl t)
    have blue : ¬Nonempty (Cycle B (2*m+2)) := fun t => ban _ (by omega) (.inr t)
    let h : DFrame R B m := ⟨s.1,s.2.1,s.2.2.1,by omega,cs,no1,no2,blue,X,nx,by omega,
      fun i mi => by rw [same]; exact (iff i).mp mi⟩
    have nd : [a,b,d].Nodup := by simp [ab,ad,bd]
    have mem : [a,b,d]⊆h.c.s := by intro i mi; change i∈cs.s; rw [same]; simp at mi; rcases mi with rfl|rfl|rfl <;> assumption
    have red : ∀ i,i∈[a,b,d] → R x i := by intro i mi; simp at mi; rcases mi with rfl|rfl|rfl <;> assumption
    have no : NoNextOutside h x := by
      intro y my p mp xp
      change p∈cs.s at mp; rw [same] at mp
      change ¬R y (cs.next p) ∧ ¬R y (cs.prev p)
      rw [next,prev]; exact ⟨fun r => touch ⟨y,p,(iff y).mp my,mp,xp,.inl r⟩,
        fun r => touch ⟨y,p,(iff y).mp my,mp,xp,.inr r⟩⟩
    have raw := noAdjacentTripleRaw h H sz ((iff x).mpr ox) nd mem red no
    simpa only [Nat.mul_succ] using raw
theorem mainFromClassicalAndTouching (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (br : BrandtInput V) (eg : EGInput V) (ram : EvenRamseyInput V) (fls : ComplementCircInput V)
    (diagonal : n=2*k → 4≤k → TouchingInput F k) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) := by
  apply mainFromClassicalAndTriple H sf hk hn order br eg ram fls
  intro e h; subst n; exact tripleFromTouching H h order (diagonal rfl h)
#print axioms tripleFromTouching
#print axioms mainFromClassicalAndTouching
#check mainFromClassicalAndTouching
end A5

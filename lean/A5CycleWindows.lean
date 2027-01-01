import A5CycleAverages
namespace A5
variable {V : Type}
set_option maxHeartbeats 1500000
private theorem bits3 : ∀ (x0 y0 x1 y1 x2 y2 : Bool), (x0=true → x1=true → False) →
  (y0=true → y1=true → False) →
  (x1=true → x2=true → False) →
  (y1=true → y2=true → False) →
  (x0=true → y1=true → False) →
  (y0=true → x1=true → False) →
  (x0=true → y2=true → False) →
  (y0=true → x2=true → False) →
  (x1=true → y2=true → False) →
  (y1=true → x2=true → False) → ((if x0 then 1 else 0)+(if y0 then 1 else 0))+(((if x1 then 1 else 0)+(if y1 then 1 else 0))+(((if x2 then 1 else 0)+(if y2 then 1 else 0))+(0)))≤2 := by
  intro x0 y0 x1 y1 x2 y2
  cases x0 <;> cases y0 <;> cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> simp <;> decide

theorem localWindow3 {G : Graph V} {n : Nat} (c : Cycle G n) (x y : V)
    (sx : ∀a,a∈c.s → G x a → ¬G x (c.next a)) (sy : ∀a,a∈c.s → G y a → ¬G y (c.next a))
    (cx : ∀a,a∈c.s → ∀d,1≤d → d≤2 → G x a → ¬G y (iterateStep c.next a d))
    (cy : ∀a,a∈c.s → ∀d,1≤d → d≤2 → G y a → ¬G x (iterateStep c.next a d))
    (a : V) (ma : a∈c.s) : cycleWindow c.next (marks G x y) 3 a≤2 := by
  let f := iterateStep c.next a
  have m (j : Nat) : f j∈c.s := traceInside c ma j
  have ss (z : V) (hh : ∀u,u∈c.s → G z u → ¬G z (c.next u)) (j : Nat)
      (a1 : flagEdge G z (f j)=true) (a2 : flagEdge G z (f (j+1))=true) : False :=
    hh _ (m _) ((flagEdge_iff ..).mp a1) ((flagEdge_iff ..).mp a2)
  have cr (z v : V) (hh : ∀u,u∈c.s → ∀d,1≤d → d≤2 → G z u → ¬G v (iterateStep c.next u d))
      (j d : Nat) (lo : 1≤d) (hi : d≤2) (a1 : flagEdge G z (f j)=true) (a2 : flagEdge G v (f (j+d))=true) : False := by
    apply hh _ (m j) d lo hi ((flagEdge_iff ..).mp a1)
    rw [show iterateStep c.next (f j) d = f (j+d) from iterateAdd ..]
    exact (flagEdge_iff ..).mp a2
  exact bits3 (flagEdge G x (f 0)) (flagEdge G y (f 0)) (flagEdge G x (f 1)) (flagEdge G y (f 1)) (flagEdge G x (f 2)) (flagEdge G y (f 2))
    (ss x sx 0) (ss y sy 0) (ss x sx 1) (ss y sy 1) (cr x y cx 0 1 (by decide) (by decide)) (cr y x cy 0 1 (by decide) (by decide)) (cr x y cx 0 2 (by decide) (by decide)) (cr y x cy 0 2 (by decide) (by decide)) (cr x y cx 1 1 (by decide) (by decide)) (cr y x cy 1 1 (by decide) (by decide))

private theorem bits4 : ∀ (x0 y0 x1 y1 x2 y2 x3 y3 : Bool), (x0=true → x1=true → False) →
  (y0=true → y1=true → False) →
  (x1=true → x2=true → False) →
  (y1=true → y2=true → False) →
  (x2=true → x3=true → False) →
  (y2=true → y3=true → False) →
  (x0=true → y1=true → False) →
  (y0=true → x1=true → False) →
  (x0=true → y2=true → False) →
  (y0=true → x2=true → False) →
  (x0=true → y3=true → False) →
  (y0=true → x3=true → False) →
  (x1=true → y2=true → False) →
  (y1=true → x2=true → False) →
  (x1=true → y3=true → False) →
  (y1=true → x3=true → False) →
  (x2=true → y3=true → False) →
  (y2=true → x3=true → False) → ((if x0 then 1 else 0)+(if y0 then 1 else 0))+(((if x1 then 1 else 0)+(if y1 then 1 else 0))+(((if x2 then 1 else 0)+(if y2 then 1 else 0))+(((if x3 then 1 else 0)+(if y3 then 1 else 0))+(0))))≤2 := by
  intro x0 y0 x1 y1 x2 y2 x3 y3
  cases x0 <;> cases y0 <;> cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> cases x3 <;> cases y3 <;> simp <;> decide

theorem localWindow4 {G : Graph V} {n : Nat} (c : Cycle G n) (x y : V)
    (sx : ∀a,a∈c.s → G x a → ¬G x (c.next a)) (sy : ∀a,a∈c.s → G y a → ¬G y (c.next a))
    (cx : ∀a,a∈c.s → ∀d,1≤d → d≤3 → G x a → ¬G y (iterateStep c.next a d))
    (cy : ∀a,a∈c.s → ∀d,1≤d → d≤3 → G y a → ¬G x (iterateStep c.next a d))
    (a : V) (ma : a∈c.s) : cycleWindow c.next (marks G x y) 4 a≤2 := by
  let f := iterateStep c.next a
  have m (j : Nat) : f j∈c.s := traceInside c ma j
  have ss (z : V) (hh : ∀u,u∈c.s → G z u → ¬G z (c.next u)) (j : Nat)
      (a1 : flagEdge G z (f j)=true) (a2 : flagEdge G z (f (j+1))=true) : False :=
    hh _ (m _) ((flagEdge_iff ..).mp a1) ((flagEdge_iff ..).mp a2)
  have cr (z v : V) (hh : ∀u,u∈c.s → ∀d,1≤d → d≤3 → G z u → ¬G v (iterateStep c.next u d))
      (j d : Nat) (lo : 1≤d) (hi : d≤3) (a1 : flagEdge G z (f j)=true) (a2 : flagEdge G v (f (j+d))=true) : False := by
    apply hh _ (m j) d lo hi ((flagEdge_iff ..).mp a1)
    rw [show iterateStep c.next (f j) d = f (j+d) from iterateAdd ..]
    exact (flagEdge_iff ..).mp a2
  exact bits4 (flagEdge G x (f 0)) (flagEdge G y (f 0)) (flagEdge G x (f 1)) (flagEdge G y (f 1)) (flagEdge G x (f 2)) (flagEdge G y (f 2)) (flagEdge G x (f 3)) (flagEdge G y (f 3))
    (ss x sx 0) (ss y sy 0) (ss x sx 1) (ss y sy 1) (ss x sx 2) (ss y sy 2) (cr x y cx 0 1 (by decide) (by decide)) (cr y x cy 0 1 (by decide) (by decide)) (cr x y cx 0 2 (by decide) (by decide)) (cr y x cy 0 2 (by decide) (by decide)) (cr x y cx 0 3 (by decide) (by decide)) (cr y x cy 0 3 (by decide) (by decide)) (cr x y cx 1 1 (by decide) (by decide)) (cr y x cy 1 1 (by decide) (by decide)) (cr x y cx 1 2 (by decide) (by decide)) (cr y x cy 1 2 (by decide) (by decide)) (cr x y cx 2 1 (by decide) (by decide)) (cr y x cy 2 1 (by decide) (by decide))

#print axioms localWindow4
end A5



import A5Remaining
namespace A5
variable {V : Type} [DecidableEq V]

theorem criticalFloor {k n : Nat} : n-1+(k-1)≤CriticalSize n k := by
  unfold CriticalSize; split; exact Nat.le_max_left ..; exact Nat.le_refl _

/-- Once a red cycle two short of the target is found, it can be
promoted to one short. The existence of the shorter cycle is not assumed
globally: it appears explicitly on the left of this implication. -/
theorem promoteShortCycle (H : Host V) {F R B : Graph V} {k n : Nat}
    (hk : 3≤k) (hn : 2*k+2≤n) (order : H.all.length=CriticalSize n k) (s : Safe F R B n (2*k)) :
    Nonempty (Cycle R (n-2)) → Nonempty (Cycle R (n-1)) := by
  rintro ⟨c⟩; apply Classical.byContradiction; intro no
  obtain ⟨w,nw,lw,mw⟩ := outside H c.nd
  have floor := @criticalFloor k n; have lc := c.len
  apply s.2.2.2.2.2 (alternatingBlueCycle s.1 s.2.1 s.2.2.1 hk (by omega) c _ _ nw
    (fun a ma => (mw a).mp ma) (by omega))
  · rwa [show n-2+1=n-1 by omega]
  rw [show n-2+2=n by omega]; exact s.2.2.2.2.1

/-- Exact complement size around a one-short cycle. This includes the
parity range exclusion, not just the trivial upper bound from counting. -/
theorem shortCycleOutside (H : Host V) {F R B : Graph V} {k n : Nat}
    (hk : 3≤k) (hn : 2*k≤n) (order : H.all.length=CriticalSize n k) (s : Safe F R B n (2*k))
    (c : Cycle R (n-1)) (noNext : ¬Nonempty (Cycle R (n+1))) :
    (n%2=0 ∨ 3*k≤n) ∧ ∃ w : List V, w.Nodup ∧ w.length=k-1 ∧ ∀ i, i∈w ↔ i∉c.s := by
  obtain ⟨w,nw,lw,mw⟩ := outside H c.nd
  have lc := c.len; have floor := @criticalFloor k n
  have bound : w.length<k := by
    by_cases diagonal : n=2*k
    · have even : n%2=0 := by omega
      simp [CriticalSize,even] at order; omega
    apply Nat.lt_of_not_ge; intro big
    exact s.2.2.2.2.2 (alternatingBlueCycle s.1 s.2.1 s.2.2.1 hk (by omega) c
      (by rw [show n-1+1=n by omega]; exact s.2.2.2.2.1)
      (by rwa [show n-1+2=n+1 by omega]) nw (fun a ma => (mw a).mp ma) big)
  refine ⟨?_,w,nw,by omega,mw⟩
  by_cases odd : n%2=1
  · right; simp [CriticalSize,odd] at order
    have := Nat.le_max_right (n-1+(k-1)) (4*k-2); omega
  left; omega

theorem rawFromShortCycle (H : Host V) {F R B : Graph V} {k n : Nat}
    (hk : 3≤k) (hn : 2*k≤n) (order : H.all.length=CriticalSize n k) (s : Safe F R B n (2*k))
    (c : Cycle R (n-1)) (noNext : ¬Nonempty (Cycle R (n+1)))
    (one : ∀ x, x∉c.s → ∀ a b, a∈c.s → b∈c.s → R x a → R x b → a=b) :
    (n%2=0 ∨ 3*k≤n) ∧ Nonempty (RawLarge R n k) := by
  obtain ⟨range,w,nw,lw,mw⟩ := shortCycleOutside H hk hn order s c noNext
  exact ⟨range,⟨⟨⟨c.s,w,c.len,lw,c.nd,nw,mw⟩,fun x mx => one x ((mw x).mp mx)⟩⟩⟩
#print axioms promoteShortCycle
#print axioms shortCycleOutside
#print axioms rawFromShortCycle
end A5


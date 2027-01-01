import A5TwoCut
namespace A5
set_option maxHeartbeats 1400000
variable {V : Type} [DecidableEq V]

/-- In a direction chosen on C, two distinct old red neighbours of x
have neither a red successor edge nor a red successor path via a fresh y. -/
theorem noShiftJoin {R : Graph V} (sr : Simple R) {n : Nat} (c : Cycle R n)
    (len : 3≤n) (no1 : ¬Nonempty (Cycle R (n+1))) (no2 : ¬Nonempty (Cycle R (n+2)))
    {x a b : V} (off : x∉c.s) (ha : a∈c.s) (hb : b∈c.s) (ab : a≠b)
    (xa : R x a) (xb : R x b) :
    ¬R (c.next a) (c.next b) ∧
      (∀ y, y∉c.s → x≠y → R y (c.next a) → ¬R y (c.next b)) := by
  let f := iterateStep c.next a
  obtain ⟨ret,_,enum⟩ := cycleTrace c ha
  obtain ⟨j,mj,fj⟩ := List.mem_map.mp ((enum b).mp hb)
  have lt := List.mem_range.mp mj
  have lo : 2≤j := by
    cases j with
    | zero => exact False.elim (ab fj)
    | succ i => cases i with
      | zero => exact False.elim (noConsecutiveExternal sr c len no1 off ha xa (show R x (iterateStep c.next a 1) by rw [fj]; exact xb))
      | succ i => omega
  have hi : j+1<n := by
    by_cases en : j+1=n
    · have endret : f n=a := ret
      have nb : c.next b=a := by rw [← fj]; exact (show f (j+1) = a from en ▸ endret)
      exact False.elim (noConsecutiveExternal sr c len no1 off hb xb (nb ▸ xa))
    omega
  have head : Chain R a [x] (f j) := ⟨sr.2 _ _ xa,(by change R x (iterateStep c.next a j); rw [fj]; exact xb)⟩
  have succEq : f (j+1)=c.next b := congrArg c.next fj
  constructor
  · intro e
    have z := twoCut sr c ha lo hi [x] [] (by simp)
      (by intro v mv; simp at mv; exact mv ▸ off) head (by change R (c.next a) (f (j+1)); rw [succEq]; exact e)
    exact no1 (by simpa using z)
  · intro y oy ne ya yb
    have z := twoCut sr c ha lo hi [x] [y] (by simpa using ne)
      (by intro v mv; simp at mv; rcases mv with rfl|rfl; exact off; exact oy)
      head (show Chain R (c.next a) [y] (f (j+1)) from ⟨sr.2 _ _ ya,(by change R y (f (j+1)); rw [succEq]; exact yb)⟩)
    exact no2 (by simpa [Nat.add_assoc] using z)

def reverseCycle {R : Graph V} (sr : Simple R) {n : Nat} (c : Cycle R n) : Cycle R n := by
  have prev (t : V) (mt : t∈c.s) : c.prev t∈c.s ∧ c.next (c.prev t)=t := by
    obtain ⟨v,mv,eq⟩ := incoming c t mt
    have e : c.prev t=v := eq ▸ c.inv v mv
    exact ⟨e ▸ mv, e ▸ eq⟩
  refine ⟨c.s,c.nd,c.len,c.prev,c.next,fun t mt => (prev t mt).1,fun t mt => (prev t mt).2,
    fun t mt => Ne.symm (c.diff t mt),?_,?_⟩
  · intro t mt; have ed := c.edge _ (prev t mt).1; rw [(prev t mt).2] at ed; exact sr.2 _ _ ed
  · intro a P stable; apply c.cut a P
    intro t mt ne ns
    have e := c.inv t mt
    have eq := stable (c.next t) (c.inside t mt) ns (by rw [e]; exact ne)
    rw [e] at eq; exact eq.symm

/-- Both shifted sets are cliques in the other colour, and are disjoint
from the red relation internally even when the edge colours may overlap. -/
theorem shiftsPure {R B : Graph V} (sr : Simple R) (cover : ∀ a b, a≠b → R a b ∨ B a b)
    {n : Nat} (c : Cycle R n) (len : 3≤n) (no1 : ¬Nonempty (Cycle R (n+1)))
    (no2 : ¬Nonempty (Cycle R (n+2))) {x a b : V} (off : x∉c.s) (ha : a∈c.s)
    (hb : b∈c.s) (ab : a≠b) (xa : R x a) (xb : R x b) :
    (B (c.next a) (c.next b) ∧ ¬ R (c.next a) (c.next b)) ∧
    (B (c.prev a) (c.prev b) ∧ ¬ R (c.prev a) (c.prev b)) := by
  have shift (d : Cycle R n) (off' : x∉d.s) (ha' : a∈d.s) (hb' : b∈d.s) :
      B (d.next a) (d.next b) ∧ ¬R (d.next a) (d.next b) := by
    have neg := (noShiftJoin sr d len no1 no2 off' ha' hb' ab xa xb).1
    have diff : d.next a≠d.next b := fun eq => ab ((d.inv a ha').symm.trans ((congrArg d.prev eq).trans (d.inv b hb')))
    exact ⟨(cover _ _ diff).resolve_left neg,neg⟩
  exact ⟨shift c off ha hb,shift (reverseCycle sr c) off ha hb⟩

#print axioms noShiftJoin
#print axioms reverseCycle
#print axioms shiftsPure
end A5




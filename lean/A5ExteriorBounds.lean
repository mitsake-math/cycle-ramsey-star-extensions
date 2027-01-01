import A5CycleWindows
namespace A5
variable {V : Type} [DecidableEq V]
def MaxCycleAt (B : Graph V) (n : Nat) := ∀m,n<m → ¬Nonempty (Cycle B m)

theorem rimBoundEdge {B : Graph V} (sb : Simple B) {n : Nat} (c : Cycle B n) (len : 3≤n)
    (maxi : MaxCycleAt B n) {x y : V} (ox : x∉c.s) (oy : y∉c.s) (xy : B x y) :
    3*(degOn B x c.s+degOn B y c.s)≤2*n := by
  have sx := fun z oz a ma => @noConsecutiveExternal V _ B sb n c len (maxi _ (by omega)) z a oz ma
  have cr (v w : V) (ov : v∉c.s) (ow : w∉c.s) (vw : B v w) (a : V) (ma : a∈c.s)
      (d : Nat) (lo : 1≤d) (hi : d≤2) (va : B v a) (wb : B w (iterateStep c.next a d)) : False :=
    noExternalJoin sb c len (maxi _ (by omega)) (maxi _ (by omega)) ma ov ow va (by omega) wb vw
  have h := windowDegreeBound c x y 3 2 (localWindow3 c x y (sx x ox) (sx y oy)
    (cr x y ox oy xy) (cr y x oy ox (sb.2 _ _ xy)))
  simpa [Nat.mul_comm n 2] using h

theorem rimBoundCommon {B : Graph V} (sb : Simple B) {n : Nat} (c : Cycle B n) (len : 4≤n)
    (maxi : MaxCycleAt B n) {x y z : V} (ox : x∉c.s) (oy : y∉c.s) (oz : z∉c.s)
    (xy : x≠y) (xz : B x z) (zy : B z y) :
    4*(degOn B x c.s+degOn B y c.s)≤2*n := by
  have sx := fun z' oz' a ma => @noConsecutiveExternal V _ B sb n c (by omega) (maxi _ (by omega)) z' a oz' ma
  have cr (v w : V) (ov : v∉c.s) (ow : w∉c.s) (vw : v≠w) (vz : B v z) (zw : B z w)
      (a : V) (ma : a∈c.s) (d : Nat) (lo : 1≤d) (hi : d≤3) (va : B v a)
      (wb : B w (iterateStep c.next a d)) : False := by
    have a1 : v≠z := by rintro rfl;exact sb.1 _ vz
    have a2 : z≠w := by rintro rfl;exact sb.1 _ zw
    have cyc := replaceArc c ma lo (by omega) [v,z,w] (by simp [vw,a1,a2])
      (by intro i mi;simp at mi;rcases mi with rfl|rfl|rfl <;> assumption)
      (show Chain B a [v,z,w] (iterateStep c.next a d) from ⟨sb.2 _ _ va,vz,zw,wb⟩) (by simp <;> omega)
    exact maxi _ (by simp <;> omega) cyc
  have h := windowDegreeBound c x y 4 2 (localWindow4 c x y (sx x ox) (sx y oy)
    (cr x y ox oy xy xz zy) (cr y x oy ox (Ne.symm xy) (sb.2 _ _ zy) (sb.2 _ _ xz)))
  simpa [Nat.mul_comm n 2] using h
#print axioms rimBoundEdge
#print axioms rimBoundCommon
end A5


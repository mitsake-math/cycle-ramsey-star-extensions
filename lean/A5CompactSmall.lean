import A5Pack4Cert
import A5Pack5Cert
import A5Pack6Cert
import A5Pack7Cert
import A5Pack8Cert
import A5Pack9Cert
import A5Pack10Cert
import A5Pack11Cert
import A5Pack12Cert
import A5Pack13Cert
import A5Pack14Cert
import A5OrdinaryOrder
namespace A5
variable {V:Type} [DecidableEq V]
theorem penultimateFourteenLocal {G:Graph V} {U:List V} (sg:Simple G) (nu:U.Nodup) (big:4≤U.length)
    (non:¬BipartiteOn (OnSet G U)) (dense:(U.length-1)*(U.length-1)+4<4*edgeCount G U)
    (c:Cycle (OnSet G U) U.length) (small:U.length≤14) : Nonempty (Cycle (OnSet G U) (U.length-1)):=by
  classical
  apply Classical.byContradiction;intro no
  obtain ⟨p,data⟩:=Pen.countermodel sg nu big non dense c no
  have lab:U.length=4 ∨ U.length=5 ∨ U.length=6 ∨ U.length=7 ∨ U.length=8 ∨ U.length=9 ∨ U.length=10 ∨ U.length=11 ∨ U.length=12 ∨ U.length=13 ∨ U.length=14:=by omega
  rcases lab with e|e|e|e|e|e|e|e|e|e|e
  · rw [e] at data;exact Pen.P4.impossible data
  · rw [e] at data;exact Pen.P5.impossible data
  · rw [e] at data;exact Pen.P6.impossible data
  · rw [e] at data;exact Pen.P7.impossible data
  · rw [e] at data;exact Pen.P8.impossible data
  · rw [e] at data;exact Pen.P9.impossible data
  · rw [e] at data;exact Pen.P10.impossible data
  · rw [e] at data;exact Pen.P11.impossible data
  · rw [e] at data;exact Pen.P12.impossible data
  · rw [e] at data;exact Pen.P13.impossible data
  · rw [e] at data;exact Pen.P14.impossible data
theorem penultimateFourteen (H:Host V) (sz:H.all.length≤14) : DensePenultimateInput V:=by
  intro G U sg nu big non dense ham
  obtain ⟨c⟩:=ham
  refine penultimateFourteenLocal sg nu big non dense c ?_
  exact Nat.le_trans (size_le nu (w:=H.all) (fun t _=>H.full t)) sz
theorem penultimateTwelve (H:Host V) (sz:H.all.length≤12) : DensePenultimateInput V:=
  penultimateFourteen H (by omega)
theorem mainForOrderAtMostFourteen (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (sz : H.all.length≤14) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) :=
  mainFromPenultimate H sf hk hn order (penultimateFourteen H sz)

theorem mainForOrderAtMostTwelve (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (sz : H.all.length≤12) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) :=
  mainFromPenultimate H sf hk hn order (penultimateTwelve H sz)

theorem ordinarySmallOrder {n k:Nat} (hk:3≤k) (hn:2*k≤n) (sz:CriticalSize n k≤14):
    OrdinaryCritical n (2*k) (CriticalSize n k) :=
  ordinaryCycleOrderFromPenultimate hk hn (penultimateFourteen (finiteHost _) (by
    change (List.finRange _).length≤14;simpa using sz))
theorem ordinarySmallStar (H:Host V) {k n:Nat} (hk:3≤k) (hn:2*k≤n) (eq:H.all.length=CriticalSize n k)
    (sz:H.all.length≤14) :
    Maximum (fun (_ _:V)=>False) n (2*k) (if n%2=1 ∧ n≤3*k then 2*k else k+2) :=
    ordinaryMaximumFromPenultimate H hk hn eq (penultimateFourteen H sz)

theorem ordinaryTenSix (H:Host V) (eq:H.all.length=11) :
    OrdinaryCritical 10 6 11 ∧ Maximum (fun (_ _:V)=>False) 10 6 5 :=
    ⟨ordinarySmallOrder (n:=10) (k:=3) (by decide) (by decide) (by decide),
    ordinarySmallStar H (n:=10) (k:=3) (by decide) (by decide) eq (by omega)⟩
theorem ordinaryElevenSix (H:Host V) (eq:H.all.length=12) :
    OrdinaryCritical 11 6 12 ∧ Maximum (fun (_ _:V)=>False) 11 6 5 :=
    ⟨ordinarySmallOrder (n:=11) (k:=3) (by decide) (by decide) (by decide),
    ordinarySmallStar H (n:=11) (k:=3) (by decide) (by decide) eq (by omega)⟩
theorem ordinaryEightEight (H:Host V) (eq:H.all.length=10) :
    OrdinaryCritical 8 8 10 ∧ Maximum (fun (_ _:V)=>False) 8 8 6 :=
    ⟨ordinarySmallOrder (n:=8) (k:=4) (by decide) (by decide) (by decide),
    ordinarySmallStar H (n:=8) (k:=4) (by decide) (by decide) eq (by omega)⟩
#print axioms penultimateFourteenLocal
#print axioms mainForOrderAtMostFourteen
#print axioms penultimateTwelve
#print axioms mainForOrderAtMostTwelve
#print axioms ordinaryTenSix
#print axioms ordinaryElevenSix
#print axioms ordinaryEightEight
end A5


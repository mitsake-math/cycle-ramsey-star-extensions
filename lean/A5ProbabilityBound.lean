import A5ThreeMatchingSlot
namespace A5.Components
open TCount
theorem monoBinom(n i:Nat):binom n i≤binom (n+1) i:=by
  cases i with|zero=>cases n <;> simp [binom]|succ i=>rw [binom];omega
theorem monoBinomAny{n t:Nat}(le:n≤t)(i:Nat):binom n i≤binom t i:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le le;induction d with|zero=>simp|succ d ih=>exact Nat.le_trans (ih (by omega)) (monoBinom _ _)
theorem binomBlocks(n d r:Nat):d*binom n r≤binom (n+d) (r+1):=by
  induction d with
  | zero=>simp
  | succ d ih=>
    have s:=monoBinomAny (show n≤n+d by omega) r
    rw [Nat.succ_mul,show n+(d+1)=n+d+1 by omega,binom];omega
theorem binomGrid(m d:Nat):m^d≤binom (m*d) d:=by
  induction d with
  | zero=>simp [binom]
  | succ d ih=>
    rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_comm (m^d) m]
    exact Nat.le_trans (Nat.mul_le_mul_left m ih) (binomBlocks _ _ _)
theorem binomPowerLower(N d:Nat)(pd:0<d)(enough:d≤N):N^d≤(2*d)^d*binom N d:=by
  let m:=N/d
  have pm:0<m:=Nat.div_pos enough pd
  have mod:=Nat.mod_lt N pd;have split:=Nat.mod_add_div N d
  have dd:d≤d*m:=by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left d (show 1≤m by omega))
  have proj:m*d≤N:=by dsimp [m];have h:=Nat.div_mul_le_self N d;exact h
  have cap:N≤(2*d)*m:=by rw [Nat.mul_assoc];change N≤2*(d*(N/d));change d≤d*(N/d) at dd;omega
  have b:=Nat.le_trans (binomGrid m d) (monoBinomAny proj d)
  have h:=Nat.pow_le_pow_left cap d;rw [Nat.mul_pow] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ b)
variable {V:Type} [DecidableEq V]
def predicted(k:Nat):Nat:=if k=3 then 4 else k
theorem fullDegree(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n<3*k)){G:Graph V}(sg:Simple G)(ok:Feasible G n k)(eq:(supportKey H.all G).length=2*k):
    Maximum G n (2*k) (predicted k):=by
  by_cases three:k=3
  · subst k;exact threeMatchingDegree H hn ord range sg ok eq
  · simpa [predicted,three] using fullMatchingDegree H (by omega) hn ord range sg ok eq
/-- Integer form of the fixed-k limiting probability: the failure fraction is at
most a k-dependent explicit constant divided by N. No analytic packages needed. -/
theorem concentration(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n<3*k)):
    let N:=H.all.length;let A:=allGraphs H.all H.nd
    N*countS A (fun G=>Feasible G n k ∧ ¬Maximum G n (2*k) (predicted k))≤
      (((2*k-1+1)*2^pairsN (2*k-1))*(2*(2*k))^(2*k))*countS A (fun G=>Feasible G n k):=by
  classical
  let N:=H.all.length;let d:=2*k;let A:=allGraphs H.all H.nd
  let F:=fun G:Graph V=>Feasible G n k
  let M:=fun G:Graph V=>(supportKey H.all G).length=d ∧ MatchingEdges G
  let B:=fun G:Graph V=>F G ∧ ¬Maximum G n (2*k) (predicted k)
  let C:=(d-1+1)*2^pairsN (d-1);let K:=(2*d)^d
  have pd:0<d:=by dsimp [d];omega
  have sz:H.all.length=n-1+(k-1):=by unfold CriticalSize at ord;split at ord <;> omega
  have en:d≤N:=by dsimp [d,N];omega
  have mono(P Q:Graph V→Prop)(incl:∀G,G∈A→P G→Q G):countS A P≤countS A Q:=by
    have dif:=countDiff A Q P incl;omega
  have bad:countS A B≤C*N^(d-1):=Nat.le_trans (mono B (fun G=>F G ∧ ¬M G) (fun G g z=>⟨z.1,fun m=>z.2 (fullDegree H hk hn ord range ((allGraphsIff H.nd G).mp g).1 z.1 m.1)⟩)) (allOtherShapes H hk hn ord range)
  have lower:binom N d≤countS A F:=Nat.le_trans (dominantLower H hk hn ord range) (mono (fun G=>F G ∧ M G) F (fun _ _ h=>h.1))
  have power:N*N^(d-1)=N^d:=by rw [Nat.mul_comm,←Nat.pow_succ];congr 1;omega
  change N*countS A B≤(C*K)*countS A F
  calc N*countS A B≤N*(C*N^(d-1)):=Nat.mul_le_mul_left _ bad
       _=C*N^d:=by rw [Nat.mul_left_comm,power]
       _≤C*(K*binom N d):=Nat.mul_le_mul_left _ (binomPowerLower N d pd en)
       _≤C*(K*countS A F):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lower)
       _=(C*K)*countS A F:=(Nat.mul_assoc C K (countS A F)).symm
#print axioms concentration
end A5.Components

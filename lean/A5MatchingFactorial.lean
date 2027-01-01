import A5ExactMatchingCount
namespace A5.Components
open TCount
def fac:Nat→Nat|0=>1|n+1=>(n+1)*fac n
def falling:Nat→Nat→Nat|_,0=>1|0,_+1=>0|n+1,k+1=>(n+1)*falling n k
theorem chooseRatio(n k:Nat):(k+1)*binom (n+1) (k+1)=(n+1)*binom n k:=by
  induction n generalizing k with
  | zero=>cases k <;> simp [binom]
  | succ n ih=>
    cases k with
    | zero=>
      have h:=ih 0
      simp only [Nat.zero_add,Nat.one_mul] at h
      have b:binom (n+1) 0=1:=rfl
      have z:binom n 0=1:=by cases n <;> rfl
      change 1*(binom (n+1) 0+binom (n+1) 1)=(n+2)*binom (n+1) 0
      rw [b,h,z];omega
    | succ k=>
      let A:=binom (n+1) (k+1);let B:=binom (n+1) (k+2)
      have h:(k+1)*A=(n+1)*binom n k:=ih k
      have v:(k+2)*B=(n+1)*binom n (k+1):=ih (k+1)
      have w:(n+1)*A=(n+1)*binom n k+(n+1)*binom n (k+1):=by unfold A;rw [binom,Nat.mul_add]
      change (k+2)*(A+B)=(n+2)*A
      rw [Nat.mul_add,Nat.succ_mul (k+1) A,v,h,Nat.succ_mul (n+1) A,w];omega
theorem fallingChoose(n k:Nat):falling n k=fac k*binom n k:=by
  induction n generalizing k with
  | zero=>cases k <;> simp [falling,fac,binom]
  | succ n ih=>
    cases k with
    | zero=>simp [falling,fac,binom]
    | succ k=>
      rw [falling,fac,ih];calc
        (n+1)*(fac k*binom n k)=fac k*((n+1)*binom n k):=Nat.mul_left_comm ..
        _=fac k*((k+1)*binom (n+1) (k+1)):=by rw [chooseRatio]
        _=(k+1)*fac k*binom (n+1) (k+1):=by rw [←Nat.mul_assoc,Nat.mul_comm (fac k) (k+1)]
theorem oddFac(k:Nat):oddProduct k*(2^k*fac k)=fac (2*k):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [show 2*(k+1)=2*k+1+1 by omega,show fac (2*k+1+1)=(2*k+1+1)*fac (2*k+1) from rfl,show fac (2*k+1)=(2*k+1)*fac (2*k) from rfl,←ih,oddProduct,fac,Nat.pow_succ,show 2*k+1+1=2*(k+1) by omega]
    ac_rfl
theorem facPos(k:Nat):0<fac k:=by induction k with|zero=>decide|succ k ih=>exact Nat.mul_pos (by omega) ih
variable {V:Type} [DecidableEq V]
theorem fallingMatchingCount(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)(range:¬(n%2=1 ∧ n<3*k)):
    countS (allGraphs H.all H.nd) (fun G=>Feasible G n k ∧ (supportKey H.all G).length=2*k) =
      falling H.all.length (2*k)/(2^k*fac k):=by
  rw [maximalMatchingCount H hk hn ord range,fallingChoose,←oddFac]
  have d:0<2^k*fac k:=Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) (facPos _)
  let b:=binom H.all.length (2*k)
  change b*oddProduct k=(oddProduct k*(2^k*fac k)*b)/(2^k*fac k)
  rw [show oddProduct k*(2^k*fac k)*b=b*oddProduct k*(2^k*fac k) by ac_rfl,Nat.mul_div_cancel _ d]
#print axioms fallingMatchingCount
end A5.Components

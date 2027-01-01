import A5MatchingRigidity
namespace A5
theorem pairsAdd (a b:Nat) : pairsN (a+b)=pairsN a+pairsN b+a*b:=by
  induction b with
  | zero=>simp [pairsN]
  | succ b ih=>
    rw [show a+(b+1)=a+b+1 by omega,pairsN,ih,pairsN,Nat.mul_succ];omega

theorem pairsMonotone {a b:Nat} (le:a≤b):pairsN a≤pairsN b:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le le;rw [pairsAdd];omega

theorem pairsConcentrate (a b:Nat) : pairsN (a+2)+pairsN (b+2)≤pairsN (a+b+2)+1 :=by
  rw [pairsN,pairsN,pairsN,pairsN,pairsN,pairsN,pairsAdd];omega

theorem cliqueCostConcentrate (w:List Nat) :
    (w.map (fun a=>pairsN (a+2))).sum+1≤pairsN (w.sum+2)+w.length :=by
  induction w with
  | nil=>decide
  | cons a w ih=>
    have e:=pairsConcentrate a w.sum
    simp only [List.map_cons,List.sum_cons,List.length_cons];omega

theorem excessMonotone {m t j:Nat} (jt:j≤t) (tm:t≤m) :
    pairsN (m-t+2)+t≤pairsN (m-j+2)+j:=by
  obtain ⟨e,rfl⟩:=Nat.exists_eq_add_of_le jt
  let s:=m-(j+e)+2
  have two:2≤s:=by dsimp [s];omega
  have de:m-j+2=s+e:=by dsimp [s];omega
  change pairsN s+_≤_;rw [de,pairsAdd s e]
  have big:e≤s*e:=by
    calc e=1*e:=by simp
         _≤s*e:=Nat.mul_le_mul_right _ (by omega)
  omega

/-- If the positive component ranks are z_i+1 and a matching of order
p−1 survives removal of one edge, the sharp numerical bound follows. -/
theorem matchingProfileCost (w:List Nat) {m p e:Nat} (budget:w.sum+w.length≤m)
    (support:2*p≤w.sum+2*w.length+2) (one:e≤1+(w.map (fun z=>pairsN (z+2))).sum) (_mm:1≤m):
    let j:=max 1 (2*p-2-m)
    e≤pairsN (m-j+2)+j :=by
  intro j
  cases w with
  | nil=>
    have psmall:p≤1:=by simpa using (show 2*p≤2 from by simpa using support) |> (fun v=> by omega)
    have jj:j=1:=by dsimp [j];omega
    rw [jj];simp at one;omega
  | cons x w=>
    let T:=x::w
    have tj:j≤T.length:=by dsimp [j,T];simp at budget support ⊢;omega
    have tm:T.length≤m:=by change (x::w).length≤m;omega
    have co:=cliqueCostConcentrate T
    have budgetT:T.sum+T.length≤m:=budget
    have sz:T.sum+2≤m-T.length+2:=by omega
    have a:=pairsMonotone sz;have b:=excessMonotone tj tm
    have sumB : (T.map (fun z=>pairsN (z+2))).sum+1≤pairsN (T.sum+2)+T.length:=co
    have rhs : pairsN (T.sum+2)+T.length≤pairsN (m-j+2)+j:=Nat.le_trans (Nat.add_le_add_right a _) b
    exact Nat.le_trans (by simpa [Nat.add_comm] using one) (Nat.le_trans sumB rhs)
#print axioms matchingProfileCost
end A5




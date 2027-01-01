import A5BalancedPath
namespace A5
variable {V :Type} [DecidableEq V] {G :Graph V}
theorem bipEdgesPlusMissing {A B : List V} (ia :IndependentOn G A) (ib :IndependentOn G B) :
    edgeCount G (A++B)+missed G A B=A.length*B.length := by
  rw [edgesAppend,emptyEdgeCount ia,emptyEdgeCount ib];simp only [Nat.zero_add,missed,←sumAdd]
  rw [sumCong A (g:=fun _=>B.length) (fun i _=>neighborsPlusHoles G i B)]
  induction A with
  | nil => simp [sumOn]
  | cons x l ih =>
    change B.length+sumOn l (fun _=>B.length)=(l.length+1)*B.length
    rw [Nat.add_mul, Nat.one_mul, ih (fun i mi j mj=>ia i (by simp [mi]) j (by simp [mj]))];omega

theorem bipMissingBudget {a m e M:Nat} (order:m≤a) (account:e+M=a*m)
    (dense:(a+m-1)*(a+m-1)+4<4*e) : M+2≤m := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le order
  have id : 4*((m+j)*m)+4≤(m+j+m-1)*(m+j+m-1)+4+4*m :=by
    cases j with
    | zero =>
      cases m with
      | zero => decide
      | succ w =>
        have ex : (w+1)+0+(w+1)-1=w+w+1:=by omega
        rw [ex];simp only [Nat.succ_eq_add_one,Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one];omega
    | succ s =>
      have ex : m+(s+1)+m-1=m+m+s:=by omega
      rw [ex];simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_comm s m,Nat.mul_assoc];omega
  omega

theorem missedMonotoneRows {A T B : List V} (nt : T.Nodup) (sub : T⊆A) :
    missed G T B≤missed G A B := by
  induction T generalizing A with
  | nil => exact Nat.zero_le _
  | cons t T ih =>
    obtain ⟨nin,nT⟩:=List.nodup_cons.mp nt
    have mt:=sub (by simp : t∈t::T)
    have e:=missedErase (G:=G) A B t mt
    have le:=ih nT (A:=A.erase t) (by
      intro z mz;exact (List.mem_erase_of_ne (show z≠t from fun h=>nin (h ▸ mz))).mpr (sub (by simp [mz])))
    change degOn (fun i j=>¬G i j) t B+missed G T B≤missed G A B;omega

theorem equalSubside {A :List V} (na:A.Nodup) {a:V} (ma:a∈A) {n:Nat} (pos:0<n) (le:n≤A.length) :
    ∃T:List V,T.Nodup ∧ a∈T ∧ T.length=n ∧ T⊆A := by
  let T:=(A.erase a).take (n-1)
  have tl:=List.length_erase_of_mem ma
  have subs:T⊆A.erase a:=List.take_subset ..
  refine ⟨a::T,List.nodup_cons.mpr ⟨fun h=>na.not_mem_erase (subs h),(na.erase a).sublist (List.take_sublist ..)⟩,by simp,?_,?_⟩
  · simp [T,tl];omega
  · intro z mz;rcases List.mem_cons.mp mz with rfl|mz;exact ma;exact List.mem_of_mem_erase (subs mz)

#print axioms bipMissingBudget
end A5



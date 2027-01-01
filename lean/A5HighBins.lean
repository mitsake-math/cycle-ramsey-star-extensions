import A5TopPrescription
namespace A5.Components
def ExactBin(n k N d count:Nat):Prop:=∃L:List (Graph (Fin N)),L.Nodup ∧ L.length=count ∧
    ∀G,G∈L ↔ Simple G ∧ Feasible G n k ∧ Maximum G n (2*k) d
theorem highBinBySize {n k N count:Nat}(hk:3≤k)(hn:2*k≤n)(ord:N=CriticalSize n k)
    (range:¬(n%2=1 ∧ n≤3*k))(numeric:topNumber N (k-1)=count):ExactBin n k N (k+2) count:=by
  let H:=finiteHost N;have size:H.all.length=N:=by simp [H,finiteHost]
  obtain ⟨nd,len,spec⟩:=prescriptionTopBin H hk hn (size.trans ord) range
  refine ⟨_,nd,?_,spec⟩;rw [len,size,numeric]
theorem qZero:ordinaryQ 0=1:=by rw [qStep];rfl
theorem qOne:ordinaryQ 1=0:=by rw [qStep];change 1-(1*ordinaryQ 0+0)=0;rw [qZero]
theorem qTwo:ordinaryQ 2=1:=by rw [qStep];change 2-(1*ordinaryQ 0+(2*ordinaryQ 1+0))=1;rw [qZero,qOne]
theorem qThree:ordinaryQ 3=4:=by rw [qStep];change 8-(1*ordinaryQ 0+(3*ordinaryQ 1+(3*ordinaryQ 2+0)))=4;rw [qZero,qOne,qTwo]
theorem Htwo(N:Nat):topNumber N 2=TCount.binom N 0+TCount.binom N 2:=by
  change TCount.binom N 0*ordinaryQ 0+(TCount.binom N 1*ordinaryQ 1+(TCount.binom N 2*ordinaryQ 2+0))=_
  simp [qZero,qOne,qTwo]
theorem Hthree(N:Nat):topNumber N 3=TCount.binom N 0+(TCount.binom N 2+TCount.binom N 3*4):=by
  change TCount.binom N 0*ordinaryQ 0+(TCount.binom N 1*ordinaryQ 1+(TCount.binom N 2*ordinaryQ 2+(TCount.binom N 3*ordinaryQ 3+0)))=_
  simp [qZero,qOne,qTwo,qThree]
theorem finiteTopBins:ExactBin 6 3 7 5 22 ∧ ExactBin 8 3 9 5 37 ∧
    ExactBin 10 3 11 5 56 ∧ ExactBin 11 3 12 5 67 ∧ ExactBin 8 4 10 6 526 ∧ ExactBin 10 4 12 6 947:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals exact highBinBySize (by decide) (by decide) (by decide +kernel) (by decide) (by simp only [Nat.reduceSub,Htwo,Hthree];decide +kernel)
#print axioms finiteTopBins
end A5.Components

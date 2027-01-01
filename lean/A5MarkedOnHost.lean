import A5MarkedLeafCount
namespace A5.Components
variable {V:Type} [DecidableEq V]
def Marked(G:Graph V)(I:List V):Prop:=∀x,x∈I→LeafAt G x
def fixedLeafNumber(n i:Nat):Nat:=(n-i)^i*ordinaryC (n-i)
theorem markedOnHost(U I:List V)(nu:U.Nodup)(ni:I.Nodup)(inc:I⊆U)(lg:3≤U.length):
    countS (allGraphs U nu) (fun G=>ConnectedOn G U ∧ Marked G I)=fixedLeafNumber U.length I.length:=by
  classical
  let D:=U.filter (fun x=>decide (x∉I))
  have dm(x:V):x∈D ↔ x∈U ∧ x∉I:=by simp [D]
  have packed:(I++D).Nodup:=List.pairwise_append.mpr ⟨ni,nu.filter _,fun x mx y my eq=>(dm y).mp my |>.2 (eq ▸ mx)⟩
  have inside(x:V):x∈I++D ↔ x∈U:=by
    rw [List.mem_append,dm];constructor
    · exact fun h=>h.elim (fun m=>inc m) (fun p=>p.1)
    · intro m;by_cases i:x∈I;exact .inl i;exact .inr ⟨m,i⟩
  have length:(I++D).length=U.length:=Nat.le_antisymm (size_le packed (fun x m=>(inside x).mp m)) (size_le nu (fun x m=>(inside x).mpr m))
  have dn:D.length=U.length-I.length:=by rw [List.length_append] at length;omega
  cases q:D with
  | nil=>
    have every(x:V)(mx:x∈U):x∈I:=by have m:=(inside x).mpr mx;simpa [q] using m
    have val:U.length-I.length=0:=by rw [←dn,q];rfl
    rw [fixedLeafNumber,val,show ordinaryC 0=0 by rw [ordinaryC,scalar],Nat.mul_zero]
    calc
      _ = countS (allGraphs U nu) (fun _=>False) := by
        apply countEq;intro G m;constructor
        · rintro ⟨con,marks⟩;obtain ⟨s,su⟩:=(allGraphsIff nu G).mp m
          obtain ⟨x,xm⟩:=List.exists_mem_of_length_pos (show 0<U.length by omega)
          have leaf:=marks x (every _ xm);obtain ⟨y,e,_⟩:=leaf
          exact leavesNonadjacent s nu lg con xm (marks x (every _ xm)) (marks y (every _ (su _ _ e).2)) e
        · exact False.elim
      _ = 0 := by simp [countS]
  | cons r T=>
    have nd:(I++r::T).Nodup:=q ▸ packed
    obtain ⟨F,nf,sz,sp⟩:=enumerateGrafts I r T nd
    have same(x:V):x∈I++r::T ↔ x∈U:=q ▸ inside x
    have le:(I++r::T).length=U.length:=q ▸ length
    have dn':(r::T).length=U.length-I.length:=q ▸ dn
    apply Eq.trans _ (sz.trans (by rw [dn'];rfl));apply countByEnumeration _ (allGraphsSize _).1 _ F nf
    intro G;rw [sp,allGraphsIff];constructor
    · rintro ⟨s,su,co,ls⟩;refine ⟨⟨s,fun x y e=>⟨(same _).mp (su _ _ e).1,(same _).mp (su _ _ e).2⟩⟩,?_,?_⟩
      · exact fun f inv x y xm ym=>co f inv x y ((same _).mpr xm) ((same _).mpr ym)
      · intro x xm;obtain ⟨b,_,e,uni⟩:=ls x xm;exact ⟨b,e,uni⟩
    · rintro ⟨⟨s,su⟩,co,ls⟩
      have sp:Supported G (I++r::T):=fun x y e=>⟨(same _).mpr (su _ _ e).1,(same _).mpr (su _ _ e).2⟩
      have cp:ConnectedOn G (I++r::T):=fun f inv x y xm ym=>co f inv x y ((same _).mp xm) ((same _).mp ym)
      refine ⟨s,sp,cp,?_⟩;intro x xm;obtain ⟨b,t,_,e,uni⟩:=prescribedNeighbours s nd (le ▸ lg) sp cp ls x xm
      exact ⟨b,t,e,uni⟩
#print axioms markedOnHost
end A5.Components

import A5TWeight
namespace A5.TCount
variable {V:Type} [DecidableEq V]
def binom : Nat→Nat→Nat
  | 0,0=>1
  | 0,_+1=>0
  | _+1,0=>1
  | n+1,k+1=>binom n k+binom n (k+1)
def subs : List V→Nat→List (List V)
  | [],0=>[[]]
  | [],_+1=>[]
  | _::_,0=>[[]]
  | a::l,k+1=>(subs l k).map (a::·)++subs l (k+1)
omit [DecidableEq V] in
theorem subsCount (l:List V) (k:Nat):(subs l k).length=binom l.length k:=by
  induction l generalizing k with
  | nil=>cases k <;> rfl
  | cons a l ih=>cases k with
    | zero=>rfl
    | succ k=>simp [subs,binom,ih]
omit [DecidableEq V] in
theorem subsSound {l t:List V} {k:Nat} (h:t∈subs l k): t.Sublist l ∧ t.length=k:=by
  induction l generalizing t k with
  | nil=>cases k <;> simp_all [subs]
  | cons a l ih=>
    cases k with
    | zero=>simp only [subs,List.mem_singleton] at h;subst t;simp
    | succ k=>
      rcases List.mem_append.mp h with m|m
      · obtain ⟨u,mu,rfl⟩:=List.mem_map.mp m
        obtain ⟨sl,le⟩:=ih mu;exact ⟨sl.cons₂ _,by simp [le]⟩
      · obtain ⟨sl,le⟩:=ih m;exact ⟨sl.cons _,le⟩
omit [DecidableEq V] in
theorem subsNodup {l:List V} (nd:l.Nodup) (k:Nat): (subs l k).Nodup:=by
  induction l generalizing k with
  | nil=>cases k <;> simp [subs]
  | cons a l ih=>
    obtain ⟨no,nd⟩:=List.nodup_cons.mp nd
    cases k with
    | zero=>simp [subs]
    | succ k=>
      refine List.pairwise_append.mpr ⟨mapDistinct (fun x y e=>List.cons.inj e|>.2) (ih nd k),ih nd (k+1),?_⟩
      intro u mu v mv e
      obtain ⟨t,_,rfl⟩:=List.mem_map.mp mu
      exact no ((subsSound mv).1.subset (e ▸ List.mem_cons_self ..))
omit [DecidableEq V] in
theorem subsFilter (l:List V) (q:V→Bool) : l.filter q∈subs l (l.filter q).length:=by
  induction l with
  | nil=>simp [subs]
  | cons a l ih=>
    by_cases eq:q a=true
    · simp [List.filter_cons,eq,subs,ih]
    · have zq:q a=false:=by cases z:q a <;> simp_all
      simp only [List.filter_cons,zq,Bool.false_eq_true,↓reduceIte]
      generalize e:(l.filter q).length=k at *
      cases k with
      | zero=>
        have z: l.filter q=[]:=List.length_eq_zero_iff.mp e
        simp [z,subs]
      | succ k=>exact List.mem_append_right _ ih
theorem subsCanonical {l t:List V} (nd:l.Nodup) {k:Nat} (m:t∈subs l k):
    l.filter (fun v=>decide (v∈t))=t:=by
  induction l generalizing t k with
  | nil=>cases k <;> simp_all [subs]
  | cons a l ih=>
    obtain ⟨na,nl⟩:=List.nodup_cons.mp nd
    cases k with
    | zero=>simp [subs] at m;subst t;simp
    | succ k=>
      rcases List.mem_append.mp m with h|h
      · obtain ⟨u,mu,rfl⟩:=List.mem_map.mp h
        have eq:l.filter (fun v=>decide (v∈a::u))=l.filter (fun v=>decide (v∈u)):=by
          apply List.filter_congr;intro v mv;have ne:v≠a:=fun z=>na (z ▸ mv);simp [ne]
        rw [List.filter_cons_of_pos (by simp),eq,ih nl mu]
      · have n:a∉t:=fun e=>na ((subsSound h).1.subset e)
        simp [List.filter_cons,n,ih nl h]
omit [DecidableEq V] in
theorem binomDrop (N:Nat) : ∀k,N<k → binom N k=0:=by
  induction N with
  | zero=>intro k h;cases k <;> simp_all [binom]
  | succ N ih=>intro k h;cases k with
    | zero=>omega
    | succ k=>simp [binom,ih k (by omega),ih (k+1) (by omega)]
@[simp] theorem binomZero (n:Nat):binom n 0=1:=by cases n <;> rfl
@[simp] theorem binomSelf (n:Nat):binom n n=1:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [binom,ih,binomDrop n (n+1) (by omega)]
theorem binomSym (a b:Nat):binom (a+b) a=binom (b+a) b:=by
  induction a generalizing b with
  | zero=>simp
  | succ a ih=>
    induction b with
    | zero=>simp
    | succ b prior=>
      have h1:binom (a+b+1) a=binom (a+b+1) (b+1):=by
        simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using ih (b+1)
      have h2:binom (a+b+1) (a+1)=binom (a+b+1) b:=by
        simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using prior
      rw [show a+1+(b+1)=(a+b+1)+1 by omega,show b+1+(a+1)=(a+b+1)+1 by omega]
      change binom (a+b+1) a+binom (a+b+1) (a+1)=binom (a+b+1) b+binom (a+b+1) (b+1)
      omega
end A5.TCount

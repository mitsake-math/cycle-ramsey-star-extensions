import A5DecorRecurrence
namespace A5.Components
open ColourWords
def nonRed (c:List Hue):Nat:=(c.filter (·!=.red)).length
def coreWords:Nat→List (List Hue)
  | 0=>[[]]
  | n+1=>(coreWords n).map (Hue.red::·)++[Hue.blue::List.replicate n .red,Hue.wild::List.replicate n .red]
theorem redNon (n:Nat):nonRed (List.replicate n .red)=0:=by simp [nonRed]
theorem redMass (n w:Nat):weight w (List.replicate n .red)=1:=by simp [weight,nWild]
theorem redOnly {c:List Hue}(h:nonRed c=0):c=List.replicate c.length .red:=by
  apply List.eq_replicate_of_mem;simpa [nonRed] using h
theorem coreMem (c:List Hue)(n:Nat):c∈coreWords n ↔ c.length=n ∧ nonRed c≤1:=by
  induction n generalizing c with
  | zero=>cases c <;> simp [coreWords,nonRed]
  | succ n ih=>
    cases c with
    | nil=>simp [coreWords]
    | cons h c=>
      cases h with
      | red=>simp [coreWords,ih,nonRed]
      | blue=>
        simp only [coreWords,List.mem_append,List.mem_map,List.cons.injEq,reduceCtorEq,false_and,exists_false,and_false,List.mem_cons,List.not_mem_nil,or_false,false_or,true_and,List.length_cons,Nat.add_right_cancel_iff]
        constructor
        · intro e;subst c;simp [nonRed]
        · rintro ⟨le,cap⟩;have z:nonRed c=0:=by simpa [nonRed] using cap
          rw [redOnly z,le]
      | wild=>
        simp only [coreWords,List.mem_append,List.mem_map,List.cons.injEq,reduceCtorEq,false_and,exists_false,and_false,List.mem_cons,List.not_mem_nil,or_false,false_or,true_and,List.length_cons,Nat.add_right_cancel_iff]
        constructor
        · intro e;subst c;simp [nonRed]
        · rintro ⟨le,cap⟩;have z:nonRed c=0:=by simpa [nonRed] using cap
          rw [redOnly z,le]
theorem coreNoDup (n:Nat):(coreWords n).Nodup:=by
  induction n with
  | zero=>simp [coreWords]
  | succ n ih=>
    refine List.pairwise_append.mpr ⟨mapDistinct (fun _ _ e=>List.cons.inj e|>.2) ih,by simp,?_⟩
    intro x mx y my eq;obtain ⟨z,_,rfl⟩:=List.mem_map.mp mx;rcases List.mem_cons.mp my with rfl|q
    · cases eq
    · have f:=List.mem_singleton.mp q;rw [f] at eq;cases eq
private theorem catS (x y:List Nat):(x++y).sum=x.sum+y.sum:=by induction x with|nil=>simp|cons a l ih=>simp [ih,Nat.add_assoc]
theorem coreSum (n w:Nat):((coreWords n).map (weight w)).sum=1+(1+w)*n:=by
  induction n with
  | zero=>simp [coreWords,weight,nWild]
  | succ n ih=>
    unfold coreWords;rw [List.map_append,catS,List.map_map]
    have e: (fun z=>weight w (Hue.red::z))=weight w:=by funext z;simp [weight,nWild]
    change ((coreWords n).map (fun z=>weight w (Hue.red::z))).sum+_=_
    rw [e,ih];simp [weight,nWild,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem nonRedCode {u:List V}(nd:u.Nodup)(t:Tmpl u):nonRed (writeCode t)=edgeCount t.blue u:=by
  classical
  rw [←countEdgeKeys];unfold writeCode encode nonRed
  have per (e:V×V)(m:e∈edges u):((tint (t.red e.1 e.2) (t.blue e.1 e.2))!=Hue.red)=flagEdge t.blue e.1 e.2:=by
    have inside:=keyMem m
    have ne:e.1≠e.2:=keyNe nd m
    rcases t.covers _ _ inside.1 inside.2 ne with rr|bb
    · by_cases b:t.blue e.1 e.2 <;> simp [tint,flagEdge,rr,b]
    · by_cases r:t.red e.1 e.2 <;> simp [tint,flagEdge,bb,r]
  have eq (l:List (V×V))(sub:l⊆edges u):((l.map (fun e=>tint (t.red e.1 e.2) (t.blue e.1 e.2))).filter (·!=Hue.red)).length=(l.filter (fun e=>flagEdge t.blue e.1 e.2)).length:=by
    induction l with
    | nil=>rfl
    | cons e l ih=>
      have h:=per e (sub (List.mem_cons_self ..))
      have z:=ih (fun _ m=>sub (List.mem_cons_of_mem _ m))
      simp only [List.map_cons,List.filter_cons,h];cases flagEdge t.blue e.1 e.2 <;> simp [z]
  exact eq _ (fun _ m=>m)
end A5.Components

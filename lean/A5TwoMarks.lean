import A5CoreEnumeration
namespace A5.Components
open ColourWords
def oneWords:Nat→List (List Hue)
  | 0=>[]
  | n+1=>(oneWords n).map (Hue.red::·)++[Hue.blue::List.replicate n .red,Hue.wild::List.replicate n .red]
theorem oneMem (c:List Hue)(n:Nat): c∈oneWords n ↔ c.length=n ∧ nonRed c=1:=by
  induction n generalizing c with
  | zero=>cases c <;> simp [oneWords,nonRed]
  | succ n ih=>
    cases c with
    | nil=>simp [oneWords]
    | cons h c=>
      cases h with
      | red=>simp [oneWords,ih,nonRed]
      | blue=>
        simp only [oneWords,List.mem_append,List.mem_map,List.cons.injEq,reduceCtorEq,false_and,exists_false,and_false,List.mem_cons,List.not_mem_nil,or_false,false_or,true_and,List.length_cons,Nat.add_right_cancel_iff]
        constructor
        · intro e;subst c;simp [nonRed]
        · rintro ⟨le,cap⟩;have z:nonRed c=0:=by simpa [nonRed] using cap
          rw [redOnly z,le]
      | wild=>
        simp only [oneWords,List.mem_append,List.mem_map,List.cons.injEq,reduceCtorEq,false_and,exists_false,and_false,List.mem_cons,List.not_mem_nil,or_false,false_or,true_and,List.length_cons,Nat.add_right_cancel_iff]
        constructor
        · intro e;subst c;simp [nonRed]
        · rintro ⟨le,cap⟩;have z:nonRed c=0:=by simpa [nonRed] using cap
          rw [redOnly z,le]
theorem oneND (n:Nat):(oneWords n).Nodup:=by
  induction n with
  | zero=>simp [oneWords]
  | succ n ih=>
    refine List.pairwise_append.mpr ⟨mapDistinct (fun _ _ e=>List.cons.inj e|>.2) ih,by simp,?_⟩
    intro x mx y my eq;obtain ⟨z,_,rfl⟩:=List.mem_map.mp mx;rcases List.mem_cons.mp my with rfl|q
    · cases eq
    · have f:=List.mem_singleton.mp q;rw [f] at eq;cases eq
private theorem catS (x y:List Nat):(x++y).sum=x.sum+y.sum:=by induction x with|nil=>simp|cons a l ih=>simp [ih,Nat.add_assoc]
theorem oneSum (n w:Nat):((oneWords n).map (weight w)).sum=(1+w)*n:=by
  induction n with
  | zero=>simp [oneWords]
  | succ n ih=>
    unfold oneWords;rw [List.map_append,catS,List.map_map]
    have e: (fun z=>weight w (Hue.red::z))=weight w:=by funext z;simp [weight,nWild]
    change ((oneWords n).map (fun z=>weight w (Hue.red::z))).sum+_=_
    rw [e,ih];simp [weight,nWild,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
def twoWords (s t:Nat):List (List Hue):=(oneWords s).flatMap (fun c=>(oneWords t).map (c++·))
theorem twoMem (c:List Hue)(s t:Nat):c∈twoWords s t ↔ c.length=s+t ∧ nonRed (c.take s)=1 ∧ nonRed (c.drop s)=1:=by
  constructor
  · intro m;obtain ⟨x,h,q⟩:=List.mem_flatMap.mp m;obtain ⟨y,k,rfl⟩:=List.mem_map.mp q;have a:=(oneMem ..).mp h;have b:=(oneMem ..).mp k
    rw [←a.1];simp [b.1,a.2,b.2]
  · rintro ⟨le,hx,hy⟩;refine List.mem_flatMap.mpr ⟨c.take s,(oneMem ..).mpr ⟨by simp [le],hx⟩,List.mem_map.mpr ⟨c.drop s,(oneMem ..).mpr ⟨by simp [le];omega,hy⟩,List.take_append_drop ..⟩⟩
theorem twoND (s t:Nat):(twoWords s t).Nodup:=by
  refine List.pairwise_flatMap.mpr ⟨fun x _=>mapDistinct (fun _ _ e=>List.append_cancel_left e) (oneND t),?_⟩
  apply List.Pairwise.imp_of_mem _ (oneND s);intro x y hx hy ne c mc d md e
  obtain ⟨p,_,rfl⟩:=List.mem_map.mp mc;obtain ⟨q,_,rfl⟩:=List.mem_map.mp md
  have h:=congrArg (List.take s) e;have lx:=(oneMem ..).mp hx;have ly:=(oneMem ..).mp hy
  have a:(x++p).take s=x:=by rw [←lx.1];simp
  have b:(y++q).take s=y:=by rw [←ly.1];simp
  exact ne (a.symm.trans (h.trans b))
theorem weightCat(w:Nat)(x y:List Hue):weight w (x++y)=weight w x*weight w y:=by simp [weight,nWild,Nat.pow_add]
private theorem mulS {A:Type}(L:List A)(f:A→Nat)(c:Nat): (L.map (fun x=>c*f x)).sum=c*(L.map f).sum:=by
  induction L with|nil=>simp|cons a l ih=>simp [ih,Nat.mul_add]
theorem twoSum (s t w:Nat):((twoWords s t).map (weight w)).sum=((1+w)*s)*((1+w)*t):=by
  let f(x:List Hue):=(oneWords t).map (x++·)
  have per(x:List Hue):((f x).map (weight w)).sum=weight w x*((1+w)*t):=by
    unfold f;rw [List.map_map];change ((oneWords t).map (fun y=>weight w (x++y))).sum=_
    simp only [weightCat,mulS,oneSum]
  have g (L:List (List Hue)):((L.flatMap f).map (weight w)).sum=(L.map (weight w)).sum*((1+w)*t):=by
    induction L with|nil=>simp|cons x l ih=>simp [catS,per,ih,Nat.add_mul]
  exact (g (oneWords s)).trans (by rw [oneSum])
#print axioms twoMem
#print axioms twoND
#print axioms twoSum
end A5.Components

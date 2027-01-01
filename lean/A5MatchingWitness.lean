import A5MatchingExample
namespace A5
namespace Fib
def FinExample (N c j:Nat) : Graph (Fin N):=fun x y=>Example c j x.val y.val
theorem finExampleSimple (N c j:Nat):Simple (FinExample N c j):=
  ⟨fun _ e=>e.1 rfl,fun i k e=>(exampleSimple c j).2 i k e⟩
theorem finExampleCount {N c j:Nat} (fit:2*j+c≤N):edgeCount (FinExample N c j) (finiteHost N).all=pairsN c+j:=by
  let U:=(finiteHost N).all
  have p:(U.map Fin.val).Perm (List.range N):=permSameLength (mapDistinct (fun _ _ e=>Fin.ext e) (finiteHost N).nd)
    (by intro t m;obtain ⟨i,_,rfl⟩:=List.mem_map.mp m;exact List.mem_range.mpr i.isLt)
    (by simp [U,finiteHost])
  rw [←countEdgeMap (G:=FinExample N c j) (D:=Example c j) Fin.val (fun _ _=>Iff.rfl) U,edgesPerm _ (exampleSimple ..) p]
  have eq:2*j+c+(N-(2*j+c))=N:=by omega
  simpa only [eq] using exampleEdgeCount c j (N-(2*j+c))

theorem exampleMatching {N c j p:Nat} (fit:2*j+c≤N) (room:2*p≤2*j+c) : Nonempty (MatchingSlots (FinExample N c j) p):=by
  let left (i:Fin p):Fin N:=⟨2*i.val,by have:=i.isLt;omega⟩
  let right (i:Fin p):Fin N:=⟨2*i.val+1,by have:=i.isLt;omega⟩
  refine ⟨⟨left,right,?_,?_,?_,?_⟩⟩
  · intro i k e;apply Fin.ext;have eq:=congrArg Fin.val e;change 2*i.val=2*k.val at eq;omega
  · intro i k e;apply Fin.ext;have eq:=congrArg Fin.val e;change 2*i.val+1=2*k.val+1 at eq;omega
  · intro i k e;have eq:=congrArg Fin.val e;change 2*i.val=2*k.val+1 at eq;omega
  · intro i;change Example c j (2*i.val) (2*i.val+1);unfold Example;have:=i.isLt;omega

def baseRep (c j x:Nat):Nat:=if x<2 then x else if x<2*j then 2*(x/2) else if x<2*j+c then 2*j else x
def slotRep (m j x:Nat):Nat:=if x<2 then x else if x<j+2 then 2*(x-1) else x+m
theorem exampleRank {N n m c j:Nat} (jpos:1≤j) (cl:2≤c) (budget:c+j=m+2) (fit:2*j+c≤N)
    (order:N=n-1+m) (nmin:2≤n) : RankTest (FinExample N c j) (n-2) :=by
  let a:Fin N:=⟨0,by omega⟩;let b:Fin N:=⟨1,by omega⟩
  have edge:FinExample N c j a b:=by change Example c j 0 1;unfold Example;omega
  have fbound (i:Fin N):baseRep c j i.val<N:=by
    unfold baseRep;have:=i.isLt
    repeat' split
    all_goals omega
  let f (i:Fin N):Fin N:=⟨baseRep c j i.val,fbound i⟩
  have inv:Invariant (dropEdge (FinExample N c j) a b) f:=by
    intro x y e;obtain ⟨orig,notPair⟩:=e;apply Fin.ext
    change baseRep c j x.val=baseRep c j y.val
    have de:¬(x.val=0 ∧ y.val=1) ∧ ¬(x.val=1 ∧ y.val=0):=by
      constructor
      · rintro ⟨ex,ey⟩;exact notPair (.inl ⟨Fin.ext ex,Fin.ext ey⟩)
      · rintro ⟨ex,ey⟩;exact notPair (.inr ⟨Fin.ext ex,Fin.ext ey⟩)
    change Example c j x.val y.val at orig;unfold Example at orig
    unfold baseRep
    repeat' split
    all_goals omega
  have hbound (i:Fin (N-m)):slotRep m j i.val<N:=by
    unfold slotRep;have:=i.isLt
    repeat' split
    all_goals omega
  let h (i:Fin (N-m)):Fin N:=⟨slotRep m j i.val,hbound i⟩
  have mono (i k:Fin (N-m)) (lt:i.val<k.val): (h i).val<(h k).val:=by
    change slotRep m j i.val<slotRep m j k.val;unfold slotRep
    repeat' split
    all_goals omega
  have ih (i k:Fin (N-m)) (eq:h i=h k):i=k:=by
    by_cases ik:i.val=k.val;exact Fin.ext ik
    have e:=congrArg Fin.val eq;rcases Nat.lt_or_gt_of_ne ik with l|l
    · exact False.elim ((Nat.ne_of_lt (mono i k l)) e)
    · exact False.elim ((Nat.ne_of_gt (mono k i l)) e)
  have fix (i:Fin (N-m)):f (h i)=h i:=by
    apply Fin.ext;change baseRep c j (slotRep m j i.val)=slotRep m j i.val
    unfold baseRep slotRep
    repeat' split
    all_goals omega
  let U:=(List.finRange (N-m)).map h
  have fixed (x:Fin N) (m:x∈U):f x=x:=by obtain ⟨i,_,rfl⟩:=List.mem_map.mp m;exact fix i
  apply (rankCriterion _ _).mp;right
  exact ⟨a,b,edge,f,U,inv,mapDistinct ih (finiteHost _).nd,
    fun x mx y my eq=>(fixed _ mx).symm.trans (eq.trans (fixed _ my)),by simp [U];omega⟩
#print axioms exampleRank
end Fib
end A5




